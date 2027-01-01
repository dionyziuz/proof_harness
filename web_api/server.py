#!/usr/bin/env python3
"""FastAPI REST + SSE Backend for Proof-Harness Self-Hostable Web UI.

Serves `web_ui/index.html` at `/` and exposes:
- Google Identity Services authentication + HMAC-SHA256 HttpOnly session cookies (`/api/auth/*`)
- Per-user isolated BYOK tier key storage (`low`/`medium`/`high`) with strict masking (`/api/keys`)
- Per-user isolated Lean 4 campaign lifecycle, preflight, tree-shaking, SSE log streaming,
  and first-class Human-Expert-in-the-Loop Steering Studio endpoints (`/api/campaigns/*`).
"""

from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
import sys
import threading
from typing import Any, AsyncIterator, Callable, Dict, List, Optional
import urllib.parse

from fastapi import Depends, FastAPI, HTTPException, Query, Request, Response
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import HTMLResponse, StreamingResponse
from pydantic import BaseModel, Field

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from core_engine.campaign_runner import CampaignManager, ConcurrencyLimitError
from core_engine.palomar_search import (
    PALOMAR_API_BASE,
    PALOMAR_WEB_BASE,
    _extract_authors,
    _extract_license,
    _http_get_json,
)
from web_api.a2a import A2AService, build_agent_card
from web_api.auth import AuthManager, AuthenticatedUser
from web_api.byok import UserKeyStore
from web_api.db import DEFAULT_DB_PATH, ProofHarnessDB
from web_api.palomar_publish import (
    GitHubPublisher,
    build_palomar_zip,
    package_palomar_bundle,
    publish_palomar_to_github,
)

WEB_UI_INDEX = PROJECT_ROOT / "web_ui" / "index.html"


# ---------------------------------------------------------------------------
# Request Schemas
# ---------------------------------------------------------------------------


class GoogleAuthRequest(BaseModel):
    credential: str = Field(..., min_length=1)


class ByokRoleUpdate(BaseModel):
    base_url: Optional[str] = None
    model: Optional[str] = None
    api_key: Optional[str] = None
    clear_key: bool = False


class ByokTierUpdate(BaseModel):
    prover: Optional[ByokRoleUpdate] = None
    synthesizer: Optional[ByokRoleUpdate] = None
    auditor: Optional[ByokRoleUpdate] = None


class ByokKeysUpdateRequest(BaseModel):
    tiers: Optional[Dict[str, ByokTierUpdate]] = None
    low: Optional[ByokTierUpdate] = None
    medium: Optional[ByokTierUpdate] = None
    high: Optional[ByokTierUpdate] = None


class EndpointPayload(BaseModel):
    base_url: str = "http://127.0.0.1:8000/v1"
    api_key_env: str = "OPENAI_API_KEY"
    model: str = "default"
    timeout_seconds: float = 300.0


class SupervisorPayload(BaseModel):
    tier: str = "medium"
    cycles: int = 5
    iterations_per_cycle: int = 6
    repair_attempts: int = 4
    max_rss_gb: float = 16.0
    enable_diversity_branching: bool = True
    enable_auto_treeshake: bool = True
    enable_tranche_audit: bool = True
    enable_subgoal_cache: bool = True
    enable_evolve_value: bool = True
    enable_preflight: bool = True
    enable_palomar_search: bool = True
    stall_threshold: int = 3
    allow_overtime: bool = True
    pause_after_cycle: bool = False


class CreateCampaignRequest(BaseModel):
    name: str = Field(..., min_length=1)
    campaign_id: Optional[str] = None
    description: str = ""
    challenge_lean: str = Field(..., min_length=1)
    test_lemmas_lean: Optional[str] = None
    steering_guidance: Optional[str] = None
    backend_mode: str = "lean_loop"
    validator_root: str = ""
    prover: Optional[EndpointPayload] = None
    synthesizer: Optional[EndpointPayload] = None
    auditor: Optional[EndpointPayload] = None
    supervisor: Optional[SupervisorPayload] = None


class FromExampleRequest(BaseModel):
    example_name: str = "number_theory_demo"
    campaign_id: Optional[str] = None
    backend_mode: Optional[str] = None
    prover: Optional[EndpointPayload] = None
    synthesizer: Optional[EndpointPayload] = None
    auditor: Optional[EndpointPayload] = None
    supervisor: Optional[SupervisorPayload] = None


class AttachWorkspaceRequest(BaseModel):
    work_dir: str = Field(..., min_length=1)
    campaign_id: Optional[str] = None
    name: Optional[str] = None


class StartRequest(BaseModel):
    dry_run: bool = False


class PreflightRequest(BaseModel):
    skip_lean: bool = False
    timeout: float = 180.0
    campaign_mode: str = Field(default="auto", pattern="^(auto|formalization|frontier)$")


class TreeshakeRequest(BaseModel):
    min_pruned_lines: int = 0
    verify_lean: bool = True
    recent_cycles: int = 3


class SteeringUpdateRequest(BaseModel):
    content: str


class SteeringRollbackRequest(BaseModel):
    backup_id: str = Field(..., min_length=1)


class SteeringDirectiveRequest(BaseModel):
    directive: str = Field(..., min_length=1)
    label: str = "Human-Expert Directive"


class CheckpointRequest(BaseModel):
    pause_after_cycle: bool


class ApproveSteeringRequest(BaseModel):
    approved_steering: Optional[str] = None
    resume: bool = True
    pause_after_cycle: Optional[bool] = None


class PalomarPackageRequest(BaseModel):
    validate_live_schema: bool = False


class PalomarPublishRequest(BaseModel):
    github_token: str = Field(..., min_length=1)
    repo_name: str = Field(..., min_length=1)
    private: bool = False


def _default_palomar_search(query: str, trust: str = "high", limit: int = 10) -> Dict[str, Any]:
    q = (query or "").strip()
    if not q:
        return {"query": "", "count": 0, "entries": [], "totals": {}}
    params = {"q": q[:500]}
    if trust in {"all", "high", "qualified"}:
        params["trust"] = trust
    url = f"{PALOMAR_API_BASE}/api/v1/results?{urllib.parse.urlencode(params)}"
    try:
        data = _http_get_json(url)
    except Exception as exc:
        return {"query": q, "count": 0, "entries": [], "totals": {}, "error": str(exc)}
    raw_entries = (data.get("entries") or [])[: max(1, min(int(limit), 25))]
    items: List[Dict[str, Any]] = []
    for e in raw_entries:
        pid = str(e.get("id") or "")
        ver = int(e.get("version", 1))
        src = e.get("source") or {}
        items.append(
            {
                "id": pid,
                "version": ver,
                "title": str(e.get("title") or "").strip(),
                "authors": _extract_authors(e),
                "license": _extract_license(e) or "UNKNOWN",
                "theorem_names": (e.get("formalization") or {}).get("theorem_names") or [],
                "abstract": str(e.get("abstract") or "").strip()[:360],
                "repository": str(src.get("repository") or ""),
                "palomar_url": f"{PALOMAR_WEB_BASE}/entry.html?id={pid}&version={ver}",
            }
        )
    return {
        "query": q,
        "count": len(items),
        "entries": items,
        "totals": data.get("totals") or {},
    }


PalomarSearcher = Callable[[str, str, int], Dict[str, Any]]


# ---------------------------------------------------------------------------
# App Factory
# ---------------------------------------------------------------------------


def create_app(
    manager: Optional[CampaignManager] = None,
    ui_index_path: Optional[Path] = None,
    auth_manager: Optional[AuthManager] = None,
    key_store: Optional[UserKeyStore] = None,
    db: Optional[ProofHarnessDB] = None,
    palomar_searcher: Optional[PalomarSearcher] = None,
    github_publisher: Optional[GitHubPublisher] = None,
) -> FastAPI:
    """Builds the FastAPI application wired to SQLite + per-user isolated `CampaignManager` instances."""
    base_mgr = manager or CampaignManager()
    auth = auth_manager or AuthManager()
    search_palomar = palomar_searcher or _default_palomar_search
    publish_github = github_publisher or publish_palomar_to_github
    if db is not None:
        db_store = db
    elif manager is not None and not os.environ.get("PROOF_HARNESS_DB_PATH"):
        db_store = ProofHarnessDB(db_path=base_mgr.campaigns_root / "proof_harness.db")
    else:
        db_store = ProofHarnessDB(db_path=DEFAULT_DB_PATH)
    keys = key_store or UserKeyStore(db=db_store)
    index_path = Path(ui_index_path or WEB_UI_INDEX)

    user_managers: Dict[str, CampaignManager] = {}
    user_managers_lock = threading.RLock()

    def get_user_root(user: AuthenticatedUser) -> Path:
        return base_mgr.campaigns_root / "users" / user.user_dir_id

    def get_user_manager(user: AuthenticatedUser) -> CampaignManager:
        with user_managers_lock:
            mgr = user_managers.get(user.user_dir_id)
            if mgr is None:
                user_root = get_user_root(user)
                user_root.mkdir(parents=True, exist_ok=True)
                mgr = CampaignManager(
                    campaigns_root=user_root,
                    examples_root=base_mgr.examples_root,
                    validator_root=base_mgr.validator_root,
                )
                user_managers[user.user_dir_id] = mgr
            return mgr

    def sync_campaign_record(user: AuthenticatedUser, camp: Dict[str, Any]) -> None:
        tier = str((camp.get("config") or {}).get("supervisor", {}).get("tier") or "medium")
        db_store.upsert_campaign(
            user_sub=user.sub,
            campaign_id=str(camp["campaign_id"]),
            name=str(camp.get("name") or camp["campaign_id"]),
            tier=tier,
            status=str(camp.get("status") or "idle"),
            work_dir=str(camp.get("work_dir") or ""),
        )

    def stop_all_managed() -> None:
        with user_managers_lock:
            mgrs = list(user_managers.values())
        for m in mgrs + [base_mgr]:
            for c in m.list_campaigns():
                if c.get("running"):
                    try:
                        m.stop_campaign(c["campaign_id"])
                    except Exception:
                        pass

    def require_user(request: Request) -> AuthenticatedUser:
        user = auth.require_user(request)
        if db_store.get_user(user.sub) is None:
            db_store.upsert_user(
                sub=user.sub,
                email=user.email,
                name=user.name,
                picture=user.picture,
                is_admin=user.is_admin,
            )
        return user

    application = FastAPI(
        title="Proof-Harness Autonomous Proving API",
        description="Self-hostable REST + SSE API for configurable Lean 4 autonomous proving campaigns.",
        version="2.0.0",
    )
    application.state.manager = base_mgr
    application.state.auth = auth
    application.state.db = db_store
    application.state.key_store = keys
    application.state.get_user_manager = get_user_manager
    application.state.stop_all_managed = stop_all_managed

    a2a_service = A2AService(
        auth=auth,
        db=db_store,
        key_store=keys,
        get_user_manager=get_user_manager,
        sync_campaign_record=sync_campaign_record,
        search_palomar=search_palomar,
    )
    application.state.a2a = a2a_service

    # -----------------------------------------------------------------------
    # Muse-Compatible A2A Agent Card & JSON-RPC 2.0 Endpoint
    # -----------------------------------------------------------------------

    @application.get("/.well-known/agent.json")
    @application.get("/.well-known/agent-card.json")
    async def api_a2a_agent_card(request: Request) -> Dict[str, Any]:
        base = os.environ.get("PROOF_HARNESS_PUBLIC_URL", "").strip() or str(request.base_url).rstrip("/")
        return build_agent_card(base)

    @application.post("/a2a")
    async def api_a2a_rpc(request: Request):
        try:
            body = await request.json()
        except Exception:
            body = None
        return await asyncio.to_thread(a2a_service.handle_rpc, request, body)

    application.add_middleware(
        CORSMiddleware,
        allow_origins=["*"],
        allow_credentials=False,
        allow_methods=["*"],
        allow_headers=["*"],
    )

    @application.get("/", response_class=HTMLResponse)
    async def serve_ui() -> HTMLResponse:
        if not index_path.is_file():
            raise HTTPException(status_code=404, detail=f"Web UI not found: {index_path}")
        return HTMLResponse(content=index_path.read_text(encoding="utf-8"))

    # -----------------------------------------------------------------------
    # Public API & Architecture Documentation Endpoint (Human + AI Discoverable)
    # -----------------------------------------------------------------------

    @application.get("/api/docs")
    @application.get("/api/documentation")
    async def api_documentation(request: Request) -> Dict[str, Any]:
        """Self-describing JSON documentation of the Proof-Harness API and 3-Layer Audit Architecture."""
        base = os.environ.get("PROOF_HARNESS_PUBLIC_URL", "").strip() or str(request.base_url).rstrip("/")
        return {
            "service": "Proof-Harness Autonomous Lean 4 Proving API",
            "version": "2.0.0",
            "base_url": base,
            "interactive_docs": {
                "swagger_ui": f"{base}/docs",
                "redoc": f"{base}/redoc",
                "openapi_schema": f"{base}/openapi.json",
                "a2a_agent_card": f"{base}/.well-known/agent.json",
                "a2a_rpc": f"{base}/a2a",
            },
            "authentication": {
                "modes": [
                    "Google Identity Services OAuth (POST /api/auth/google -> HttpOnly session cookie)",
                    "Local dev bypass (DISABLE_AUTH=1)",
                ],
                "byok_tiers": ["low", "medium", "high"],
                "public_endpoints": [
                    "GET /api/docs",
                    "GET /api/documentation",
                    "GET /api/health",
                    "GET /api/auth/config",
                    "GET /.well-known/agent.json",
                    "GET /docs",
                    "GET /redoc",
                    "GET /openapi.json",
                ],
            },
            "architecture": {
                "summary": (
                    "Proof-Harness wraps a 100% Lean 4-dedicated autonomous proving core with a "
                    "Three-Layer Verification, Synthesis & Forensic Audit Engine so long-horizon "
                    "campaigns catch syntax errors, local tactic stalls, and silent mathematical dead seams."
                ),
                "layers": [
                    {
                        "layer": 1,
                        "name": "Turn Validation (Mechanical Compiler Gate)",
                        "cadence": "Every turn inside each proving cycle",
                        "role": (
                            "Deterministic Lean 4 + Mathlib compilation (`lake env lean`) and 5-gate policy "
                            "audit (`0 sorry`, `0 admit`, standard axioms `[propext, Classical.choice, Quot.sound]` "
                            "only, Target Lock rejecting weakened `target_*` stubs)."
                        ),
                        "catches": ["syntax/type errors", "unsound axioms", "sorry leaks", "reward-hacked target stubs"],
                    },
                    {
                        "layer": 2,
                        "name": "Inter-Cycle Strategic Synthesis (Tactical Next-Step Coach)",
                        "cadence": "After every proving cycle",
                        "role": (
                            "Synthesizes compiler diagnostics, newly banked declarations, and stall-triggered "
                            "diversity briefs into concrete next-cycle subgoals and tactic skeletons, enforced by "
                            "the DEAD_SEAM Shortcut & Downstream-Seam Protection Gate."
                        ),
                        "catches": ["local tactic stalls", "redundant re-proving", "uncallable shortcut detours"],
                    },
                    {
                        "layer": 3,
                        "name": "End-of-Tranche Deep Forensic Audit (Strategic Referee)",
                        "cadence": "End of every multi-cycle tranche",
                        "role": (
                            "Audits full untruncated Lean signatures across the entire tranche, updates "
                            "`STEERING_GUIDANCE.md`, prunes dead/vacuous declarations, recalibrates milestones, "
                            "and enforces the DEAD_SEAM Asymptotic-Scale & Downstream-Caller Audit."
                        ),
                        "catches": [
                            "wrapper churn without shrinking open hypotheses",
                            "degenerate/empty core definitions",
                            "vacuous False -> Q lemmas",
                            "DEAD_SEAM scale or caller-signature mismatches",
                        ],
                    },
                ],
                "dead_seam_gate": {
                    "rule": "A 0-sorry theorem is NOT progress if its downstream consumer can never call it.",
                    "checks": [
                        "Asymptotic / Numeric Scale Satisfiability across all concrete parameters",
                        "Downstream Consumer Compatibility against the next section or target caller",
                    ],
                },
                "frontier_charter": {
                    "source": "prompts/FRONTIER_CHALLENGE_CHARTER.md",
                    "enforced_by": [
                        "scripts/preflight_challenge.py (Pre-Cycle-1 Preflight Gate)",
                        "core_engine/campaign_runner.py (End-of-Tranche Deep Audit)",
                    ],
                    "campaign_modes": {
                        "formalization": "Default — formalizes known theorems/papers cleanly without requiring an open conjecture.",
                        "frontier": (
                            "Hard-enforced — preflight FAILS unless Challenge.lean explicitly declares at least one "
                            "`[OPEN-FRONTIER WALL]` target (citing the literature boundary) alongside optional "
                            "`[STEPPING-STONE]` scaffolding targets."
                        ),
                    },
                    "optional_pre_cycle_stages": {
                        "stage_0": (
                            "POST /api/campaigns/{campaign_id}/stage0 (Optional) — Problem-Validity & 3-Zone "
                            "Climbability Rubric check (Zone 1 Too Easy vs Zone 2 Frontier Sweet Spot vs Zone 3 "
                            "Classical Brick Wall + counterexample reminder). Skip freely for straightforward formalizations."
                        ),
                        "stage_0_5": (
                            "POST /api/campaigns/{campaign_id}/preflight (Optional/Configurable) — Pre-Cycle-1 "
                            "Challenge.lean + TestLemmas.lean Lean 4 compile & hard-enforced frontier_charter gate "
                            "(supports campaign_mode: auto|formalization|frontier)."
                        ),
                    },
                },
            },
            "endpoints": {
                "auth_and_keys": [
                    "GET /api/auth/config",
                    "POST /api/auth/google",
                    "GET /api/auth/me",
                    "POST /api/auth/logout",
                    "GET /api/keys",
                    "PUT /api/keys",
                ],
                "campaigns": [
                    "GET /api/campaigns",
                    "GET /api/campaigns/{campaign_id}",
                    "POST /api/campaigns",
                    "POST /api/campaigns/from-example",
                    "POST /api/campaigns/attach",
                    "DELETE /api/campaigns/{campaign_id}/detach",
                    "POST /api/campaigns/{campaign_id}/stage0",
                    "POST /api/campaigns/{campaign_id}/preflight",
                    "POST /api/campaigns/{campaign_id}/start",
                    "POST /api/campaigns/{campaign_id}/stop",
                    "POST /api/campaigns/{campaign_id}/treeshake",
                ],
                "steering_and_checkpoints": [
                    "GET /api/campaigns/{campaign_id}/steering",
                    "PUT /api/campaigns/{campaign_id}/steering",
                    "GET /api/campaigns/{campaign_id}/steering/history",
                    "POST /api/campaigns/{campaign_id}/steering/rollback",
                    "POST /api/campaigns/{campaign_id}/steering/directive",
                    "POST /api/campaigns/{campaign_id}/checkpoint",
                    "POST /api/campaigns/{campaign_id}/approve-steering",
                ],
                "library_palomar_and_streaming": [
                    "GET /api/campaigns/{campaign_id}/library/search",
                    "GET /api/palomar/search",
                    "POST /api/campaigns/{campaign_id}/palomar/package",
                    "GET /api/campaigns/{campaign_id}/palomar/download",
                    "POST /api/campaigns/{campaign_id}/palomar/publish",
                    "GET /api/campaigns/{campaign_id}/logs",
                    "GET /api/campaigns/{campaign_id}/stream",
                ],
                "discovery_and_a2a": [
                    "GET /api/health",
                    "GET /api/docs",
                    "GET /api/documentation",
                    "GET /.well-known/agent.json",
                    "POST /a2a",
                ],
            },
        }

    # -----------------------------------------------------------------------
    # Authentication Endpoints
    # -----------------------------------------------------------------------

    @application.get("/api/auth/config")
    async def api_auth_config() -> Dict[str, Any]:
        return {
            "google_client_id": auth.google_client_id,
            "auth_required": auth.auth_required,
        }

    @application.post("/api/auth/google")
    async def api_auth_google(req: GoogleAuthRequest, response: Response) -> Dict[str, Any]:
        try:
            user = await asyncio.to_thread(auth.authenticate_google_credential, req.credential)
        except ValueError as exc:
            raise HTTPException(status_code=401, detail=str(exc)) from exc
        db_store.upsert_user(
            sub=user.sub,
            email=user.email,
            name=user.name,
            picture=user.picture,
            is_admin=user.is_admin,
        )
        auth.set_session_cookie(response, user)
        return {
            "authenticated": True,
            "user": user.to_public_dict(),
        }

    @application.get("/api/auth/me")
    async def api_auth_me(request: Request) -> Dict[str, Any]:
        user = auth.get_current_user(request)
        if user is None:
            return {
                "authenticated": False,
                "auth_required": auth.auth_required,
                "user": None,
            }
        return {
            "authenticated": True,
            "auth_required": auth.auth_required,
            "user": user.to_public_dict(),
        }

    @application.post("/api/auth/logout")
    async def api_auth_logout(response: Response) -> Dict[str, Any]:
        auth.clear_session_cookie(response)
        return {"ok": True}

    # -----------------------------------------------------------------------
    # System Health
    # -----------------------------------------------------------------------

    @application.get("/api/health")
    async def api_health() -> Dict[str, Any]:
        health = base_mgr.get_system_health()
        with user_managers_lock:
            mgrs = list(user_managers.values())
        active = health["active_campaigns"]
        total = health["total_campaigns"]
        seen_roots = {base_mgr.campaigns_root}
        for m in mgrs:
            if m.campaigns_root in seen_roots:
                continue
            seen_roots.add(m.campaigns_root)
            camps = m.list_campaigns()
            active += sum(1 for c in camps if c.get("running"))
            total += len(camps)
        health["active_campaigns"] = active
        health["total_campaigns"] = total
        health["auth_required"] = auth.auth_required
        return health

    # -----------------------------------------------------------------------
    # Per-User BYOK Key Endpoints
    # -----------------------------------------------------------------------

    @application.get("/api/keys")
    async def api_get_keys(user: AuthenticatedUser = Depends(require_user)) -> Dict[str, Any]:
        return keys.get_masked(user.sub)

    @application.put("/api/keys")
    async def api_put_keys(
        req: ByokKeysUpdateRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        payload: Dict[str, Any] = {}
        if req.tiers is not None:
            for tier_name, tier_val in req.tiers.items():
                payload[tier_name] = tier_val.model_dump(exclude_none=True)
        for tier_name in ("low", "medium", "high"):
            tier_obj = getattr(req, tier_name, None)
            if tier_obj is not None:
                payload[tier_name] = tier_obj.model_dump(exclude_none=True)
        try:
            return keys.save_updates(user.sub, payload)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc

    # -----------------------------------------------------------------------
    # Per-User Isolated Campaign Endpoints
    # -----------------------------------------------------------------------

    @application.get("/api/campaigns")
    async def api_list_campaigns(user: AuthenticatedUser = Depends(require_user)) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        campaigns = mgr.list_campaigns()
        return {"campaigns": campaigns, "count": len(campaigns)}

    @application.get("/api/campaigns/{campaign_id}")
    async def api_get_campaign(
        campaign_id: str,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            camp = mgr.get_campaign(campaign_id)
            sync_campaign_record(user, camp)
            return camp
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns", status_code=201)
    async def api_create_campaign(
        req: CreateCampaignRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        overrides: Dict[str, Any] = {
            "backend_mode": req.backend_mode,
            "validator_root": req.validator_root,
        }
        if req.prover is not None:
            overrides["prover"] = req.prover.model_dump()
        if req.synthesizer is not None:
            overrides["synthesizer"] = req.synthesizer.model_dump()
        if req.auditor is not None:
            overrides["auditor"] = req.auditor.model_dump()
        if req.supervisor is not None:
            sup_dict = req.supervisor.model_dump()
            sup_dict["max_rss_gb"] = min(float(sup_dict.get("max_rss_gb", 16.0)), 16.0)
            overrides["supervisor"] = sup_dict

        try:
            camp = mgr.create_campaign(
                name=req.name,
                campaign_id=req.campaign_id,
                description=req.description,
                challenge_lean=req.challenge_lean,
                test_lemmas_lean=req.test_lemmas_lean,
                steering_guidance=req.steering_guidance,
                config_overrides=overrides,
            )
            sync_campaign_record(user, camp)
            return camp
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc

    @application.post("/api/campaigns/from-example", status_code=201)
    async def api_create_from_example(
        req: Optional[FromExampleRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or FromExampleRequest()
        overrides: Dict[str, Any] = {}
        if body.backend_mode:
            overrides["backend_mode"] = body.backend_mode
        if body.prover is not None:
            overrides["prover"] = body.prover.model_dump()
        if body.synthesizer is not None:
            overrides["synthesizer"] = body.synthesizer.model_dump()
        if body.auditor is not None:
            overrides["auditor"] = body.auditor.model_dump()
        if body.supervisor is not None:
            sup_dict = body.supervisor.model_dump()
            sup_dict["max_rss_gb"] = min(float(sup_dict.get("max_rss_gb", 16.0)), 16.0)
            overrides["supervisor"] = sup_dict

        try:
            camp = mgr.create_from_example(
                example_name=body.example_name,
                campaign_id=body.campaign_id,
                config_overrides=overrides or None,
            )
            sync_campaign_record(user, camp)
            return camp
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/attach", status_code=201)
    async def api_attach_workspace(
        req: AttachWorkspaceRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        """Registers an existing local campaign directory without copying or moving files."""
        if not (user.is_admin or not auth.auth_required):
            raise HTTPException(
                status_code=403,
                detail="Attaching local filesystem workspaces requires admin privileges or local dev mode.",
            )
        mgr = get_user_manager(user)
        try:
            camp = mgr.attach_workspace(
                req.work_dir,
                campaign_id=req.campaign_id,
                name=req.name,
            )
            sync_campaign_record(user, camp)
            return camp
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.delete("/api/campaigns/{campaign_id}/detach")
    async def api_detach_workspace(
        campaign_id: str,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        """Unregisters an externally attached workspace without deleting any workspace files."""
        if not (user.is_admin or not auth.auth_required):
            raise HTTPException(
                status_code=403,
                detail="Detaching local filesystem workspaces requires admin privileges or local dev mode.",
            )
        mgr = get_user_manager(user)
        try:
            return mgr.detach_workspace(campaign_id)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/stage0")
    async def api_stage0_campaign(
        campaign_id: str,
        req: Optional[PreflightRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        """Optional Stage-0 Problem-Validity & 3-Zone Climbability Audit (non-blocking for formalizations)."""
        mgr = get_user_manager(user)
        body = req or PreflightRequest(skip_lean=True)
        try:
            pf = await asyncio.to_thread(
                mgr.run_preflight,
                campaign_id,
                skip_lean=True,
                timeout=body.timeout,
                campaign_mode=body.campaign_mode,
            )
            charter_path = Path(__file__).resolve().parent.parent / "prompts" / "FRONTIER_CHALLENGE_CHARTER.md"
            return {
                "stage": "0",
                "optional": True,
                "campaign_id": campaign_id,
                "campaign_mode": pf.get("campaign_mode", "formalization"),
                "ok": pf.get("ok", False),
                "checks": pf.get("checks", []),
                "errors": pf.get("errors", []),
                "rubric": {
                    "zone_1": "Too Easy / Scaffolding Only (< 10 cycles on standard tier; valid for formalization mode or [STEPPING-STONE]).",
                    "zone_2": "Frontier Sweet Spot (world-first Lean 4 wall with concrete analytic/algebraic proof mechanism; climbable to 100%).",
                    "zone_3": "80-Year Classical Brick Wall (enter only with explicit Lateral-Invariant Harvest charter).",
                    "counterexample_gate": "Stress-test every proposed frontier inequality on extremal/boundary cases before Cycle 1.",
                },
                "charter_available": charter_path.is_file(),
            }
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/preflight")
    async def api_preflight_campaign(
        campaign_id: str,
        req: Optional[PreflightRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or PreflightRequest()
        try:
            return await asyncio.to_thread(
                mgr.run_preflight,
                campaign_id,
                skip_lean=body.skip_lean,
                timeout=body.timeout,
                campaign_mode=body.campaign_mode,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/start")
    async def api_start_campaign(
        campaign_id: str,
        req: Optional[StartRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or StartRequest()
        try:
            camp = mgr.get_campaign(campaign_id)
            tier = str((camp.get("config") or {}).get("supervisor", {}).get("tier") or "medium")
            tier_creds = keys.get_tier_credentials(user.sub, tier)
            res = mgr.start_campaign(
                campaign_id,
                dry_run=body.dry_run,
                byok_tier_config=tier_creds,
                enforce_byok=True,
                is_admin=user.is_admin,
                max_active_campaigns=1,
                max_rss_cap_gb=16.0,
            )
            if isinstance(res.get("campaign"), dict):
                sync_campaign_record(user, res["campaign"])
            return res
        except ConcurrencyLimitError as exc:
            raise HTTPException(status_code=429, detail=str(exc)) from exc
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/stop")
    async def api_stop_campaign(
        campaign_id: str,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            res = await asyncio.to_thread(mgr.stop_campaign, campaign_id)
            if isinstance(res.get("campaign"), dict):
                sync_campaign_record(user, res["campaign"])
            return res
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/treeshake")
    async def api_treeshake_campaign(
        campaign_id: str,
        req: Optional[TreeshakeRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or TreeshakeRequest()
        try:
            return await asyncio.to_thread(
                mgr.run_treeshake,
                campaign_id,
                min_pruned_lines=body.min_pruned_lines,
                verify_lean=body.verify_lean,
                recent_cycles=body.recent_cycles,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    # -----------------------------------------------------------------------
    # Human-Expert-in-the-Loop Steering Studio Endpoints
    # -----------------------------------------------------------------------

    @application.get("/api/campaigns/{campaign_id}/steering")
    async def api_get_steering(
        campaign_id: str,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            content = mgr.read_steering(campaign_id)
            return {"campaign_id": campaign_id, "content": content}
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.put("/api/campaigns/{campaign_id}/steering")
    async def api_put_steering(
        campaign_id: str,
        req: SteeringUpdateRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.write_steering(campaign_id, req.content)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.get("/api/campaigns/{campaign_id}/steering/history")
    async def api_get_steering_history(
        campaign_id: str,
        limit: int = Query(default=50, ge=1, le=200),
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.list_steering_history(campaign_id, limit=limit)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/steering/rollback")
    async def api_rollback_steering(
        campaign_id: str,
        req: SteeringRollbackRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.rollback_steering(campaign_id, req.backup_id)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/steering/directive")
    async def api_append_directive(
        campaign_id: str,
        req: SteeringDirectiveRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.append_steering_directive(
                campaign_id,
                req.directive,
                author=user.email or user.name,
                label=req.label,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/checkpoint")
    async def api_set_checkpoint(
        campaign_id: str,
        req: CheckpointRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.set_checkpoint(campaign_id, req.pause_after_cycle)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/approve-steering")
    async def api_approve_steering(
        campaign_id: str,
        req: Optional[ApproveSteeringRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or ApproveSteeringRequest()
        try:
            camp = mgr.get_campaign(campaign_id)
            tier = str((camp.get("config") or {}).get("supervisor", {}).get("tier") or "medium")
            tier_creds = keys.get_tier_credentials(user.sub, tier)
            res = mgr.approve_steering(
                campaign_id,
                approved_steering=body.approved_steering,
                resume=body.resume,
                pause_after_cycle=body.pause_after_cycle,
                byok_tier_config=tier_creds,
                enforce_byok=True,
                is_admin=user.is_admin,
            )
            if isinstance(res.get("campaign"), dict):
                sync_campaign_record(user, res["campaign"])
            return res
        except ConcurrencyLimitError as exc:
            raise HTTPException(status_code=429, detail=str(exc)) from exc
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.get("/api/campaigns/{campaign_id}/library/search")
    async def api_search_library(
        campaign_id: str,
        q: str = Query(default="", max_length=200),
        limit: int = Query(default=50, ge=1, le=200),
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.search_library_signatures(campaign_id, query=q, limit=limit)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    # -----------------------------------------------------------------------
    # Palomar-Registry-Native Search, Packaging, Download & GitHub Publish
    # -----------------------------------------------------------------------

    @application.get("/api/palomar/search")
    async def api_palomar_search(
        q: str = Query(default="", max_length=500),
        trust: str = Query(default="high"),
        limit: int = Query(default=10, ge=1, le=25),
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        return await asyncio.to_thread(search_palomar, q, trust, limit)

    @application.post("/api/campaigns/{campaign_id}/palomar/package")
    async def api_palomar_package(
        campaign_id: str,
        req: Optional[PalomarPackageRequest] = None,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        body = req or PalomarPackageRequest()
        try:
            camp = mgr.get_campaign(campaign_id)
            work_dir = Path(camp["work_dir"])
            return await asyncio.to_thread(
                package_palomar_bundle,
                work_dir,
                campaign_id=campaign_id,
                campaign_name=camp["name"],
                author_name=user.name or user.email or "Proof-Harness Author",
                author_email=user.email,
                validate_live_schema=body.validate_live_schema,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.get("/api/campaigns/{campaign_id}/palomar/download")
    async def api_palomar_download(
        campaign_id: str,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Response:
        mgr = get_user_manager(user)
        try:
            camp = mgr.get_campaign(campaign_id)
            work_dir = Path(camp["work_dir"])
            bundle_dir = work_dir / "palomar_bundle"
            if not bundle_dir.is_dir():
                await asyncio.to_thread(
                    package_palomar_bundle,
                    work_dir,
                    campaign_id=campaign_id,
                    campaign_name=camp["name"],
                    author_name=user.name or user.email or "Proof-Harness Author",
                    author_email=user.email,
                    validate_live_schema=False,
                )
            zip_bytes = await asyncio.to_thread(build_palomar_zip, bundle_dir)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

        return Response(
            content=zip_bytes,
            media_type="application/zip",
            headers={
                "Content-Disposition": f'attachment; filename="{campaign_id}_palomar.zip"'
            },
        )

    @application.post("/api/campaigns/{campaign_id}/palomar/publish")
    async def api_palomar_publish(
        campaign_id: str,
        req: PalomarPublishRequest,
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            camp = mgr.get_campaign(campaign_id)
            work_dir = Path(camp["work_dir"])
            bundle_dir = work_dir / "palomar_bundle"
            if not bundle_dir.is_dir():
                await asyncio.to_thread(
                    package_palomar_bundle,
                    work_dir,
                    campaign_id=campaign_id,
                    campaign_name=camp["name"],
                    author_name=user.name or user.email or "Proof-Harness Author",
                    author_email=user.email,
                    validate_live_schema=False,
                )
            # Ephemeral PAT passed strictly in memory — NEVER saved to SQLite or disk
            return await asyncio.to_thread(
                publish_github,
                bundle_dir,
                github_token=req.github_token,
                repo_name=req.repo_name,
                private=req.private,
                description=f"{camp['name']} — Lean 4 formalization for the Palomar Registry",
                author_name=user.name or user.email or "Proof-Harness Author",
                author_email=user.email or "noreply@users.noreply.github.com",
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc
        except RuntimeError as exc:
            raise HTTPException(status_code=502, detail=str(exc)) from exc

    # -----------------------------------------------------------------------
    # Logs & SSE Stream
    # -----------------------------------------------------------------------

    @application.get("/api/campaigns/{campaign_id}/logs")
    async def api_get_logs(
        campaign_id: str,
        tail: int = Query(default=200, ge=1, le=5000),
        user: AuthenticatedUser = Depends(require_user),
    ) -> Dict[str, Any]:
        mgr = get_user_manager(user)
        try:
            return mgr.read_logs(campaign_id, tail=tail)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.get("/api/campaigns/{campaign_id}/stream")
    async def api_stream_logs(
        campaign_id: str,
        max_events: int = Query(default=0, ge=0, le=10000),
        poll_interval: float = Query(default=1.0, ge=0.05, le=10.0),
        user: AuthenticatedUser = Depends(require_user),
    ) -> StreamingResponse:
        mgr = get_user_manager(user)
        try:
            mgr.get_campaign(campaign_id)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

        async def _event_gen() -> AsyncIterator[str]:
            sent_lines = 0
            emitted = 0
            while True:
                logs_data = mgr.read_logs(campaign_id, tail=2000)
                all_lines = logs_data.get("lines", [])
                total = logs_data.get("total_lines", len(all_lines))
                if sent_lines == 0:
                    new_lines = all_lines[-100:]
                    sent_lines = total
                elif total > sent_lines:
                    delta = total - sent_lines
                    new_lines = all_lines[-delta:]
                    sent_lines = total
                else:
                    new_lines = []

                camp = mgr.get_campaign(campaign_id)
                payload = {
                    "campaign_id": campaign_id,
                    "status": camp["status"],
                    "running": camp["running"],
                    "cycle": camp["cycle"],
                    "max_cycles": camp["max_cycles"],
                    "phase": camp["phase"],
                    "pause_after_cycle": camp.get("pause_after_cycle", False),
                    "awaiting_human_approval": camp.get("awaiting_human_approval", False),
                    "proposed_steering": camp.get("proposed_steering", ""),
                    "metrics": camp["metrics"],
                    "milestones": camp.get("milestones"),
                    "new_lines": new_lines,
                    "synthesis": logs_data.get("synthesis", ""),
                }
                yield f"data: {json.dumps(payload)}\n\n"
                emitted += 1
                if max_events > 0 and emitted >= max_events:
                    break
                await asyncio.sleep(poll_interval)

        return StreamingResponse(
            _event_gen(),
            media_type="text/event-stream",
            headers={
                "Cache-Control": "no-cache",
                "Connection": "keep-alive",
                "X-Accel-Buffering": "no",
            },
        )

    return application


app = create_app()


def main() -> None:
    import uvicorn

    host = os.environ.get("HOST", "127.0.0.1")
    port = int(os.environ.get("PORT", "8055"))
    uvicorn.run("web_api.server:app", host=host, port=port, reload=False)


if __name__ == "__main__":
    main()
