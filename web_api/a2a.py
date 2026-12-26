"""Muse-compatible Agent-to-Agent (A2A) JSON-RPC 2.0 endpoint & Agent Card for Proof-Harness.

Exposes:
  - `GET /.well-known/agent.json` & `GET /.well-known/agent-card.json`
  - `POST /a2a` (JSON-RPC 2.0: `message/send`, `tasks/get`, `tasks/cancel`)

Security & BYOK guarantees:
  - User identity verified via `Authorization: Bearer <google_id_token>`, HttpOnly session cookie,
    or `DISABLE_AUTH=1` local dev bypass.
  - Per-request BYOK keys (`X-Prover-Api-Key`, `X-Prover-Base-Url`, `X-Prover-Model`, `X-Tier`,
    or `params.metadata.byok`) are kept strictly in memory for the single request — NEVER written
    to SQLite or disk, and NEVER fall back to host `.env` keys.
"""

from __future__ import annotations

import copy
from datetime import datetime, timezone
import json
from pathlib import Path
import threading
from typing import Any, Callable, Dict, List, Optional, Tuple
import uuid

from fastapi import Request
from fastapi.responses import JSONResponse

from core_engine.campaign_runner import CampaignManager, ConcurrencyLimitError
from web_api.auth import AuthManager, AuthenticatedUser
from web_api.byok import TIERS, UserKeyStore
from web_api.db import ProofHarnessDB
from web_api.palomar_publish import package_palomar_bundle


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def build_agent_card(base_url: str) -> Dict[str, Any]:
    """Builds the Muse-compatible A2A Agent Card (`/.well-known/agent.json`)."""
    root = base_url.rstrip("/")
    return {
        "name": "Proof-Harness Lean 4 & Palomar Prover Agent",
        "description": (
            "Autonomous Lean 4 + Mathlib formal theorem proving harness, Proof Pulse monitor, "
            "Human-Expert Steering Studio, Palomar Registry search, and Palomar-native preflight bundler."
        ),
        "url": f"{root}/a2a",
        "version": "1.0.0",
        "protocolVersion": "0.2.5",
        "provider": {
            "organization": "Dionyziuz",
            "url": "https://github.com/dionyziuz/proof_harness",
        },
        "capabilities": {
            "streaming": False,
            "pushNotifications": False,
            "stateTransitionHistory": True,
        },
        "defaultInputModes": ["text/plain", "application/json"],
        "defaultOutputModes": ["application/json", "text/plain"],
        "authentication": {
            "schemes": ["Bearer", "Cookie"],
            "description": (
                "Authenticate with a Google ID token (`Authorization: Bearer <id_token>`) or session cookie. "
                "Supply per-request BYOK LLM credentials via HTTP headers or `params.metadata.byok`."
            ),
            "byok_headers": [
                "X-Prover-Api-Key",
                "X-Prover-Base-Url",
                "X-Prover-Model",
                "X-Synthesizer-Api-Key",
                "X-Auditor-Api-Key",
                "X-Tier",
            ],
            "byok_policy": "Ephemeral per-request BYOK keys are never persisted to SQLite or disk; host .env keys are never used.",
        },
        "skills": [
            {
                "id": "prove_lean_campaign",
                "name": "Prove Lean 4 Campaign",
                "description": "Create and/or launch an isolated Lean 4 proving campaign with BYOK credentials (or dry_run=true).",
                "tags": ["lean4", "prover", "byok", "campaign"],
                "examples": ["Start a dry-run proving campaign for target_even_add."],
            },
            {
                "id": "proof_pulse_status",
                "name": "Proof Pulse Status",
                "description": "Inspect high-signal campaign status: cycle progress, target theorem checklist, verified decls, and strategic brief.",
                "tags": ["status", "pulse", "monitoring"],
                "examples": ["What is the current status of campaign nt_demo?"],
            },
            {
                "id": "steer_campaign",
                "name": "Steer Campaign",
                "description": "Inject a timestamped human-expert steering directive into STEERING_GUIDANCE.md with automatic backup snapshot.",
                "tags": ["steering", "human-in-the-loop"],
                "examples": ["Steer campaign nt_demo: Lock top-down seam and ban wrapper churn."],
            },
            {
                "id": "search_palomar",
                "name": "Search Palomar Registry",
                "description": "Search machine-checked Lean 4 theorems on the public Palomar Registry for reuse and prior-art attribution.",
                "tags": ["palomar", "search", "mathlib"],
                "examples": ["Search Palomar for Sylvester sequence irrationality proofs."],
            },
            {
                "id": "package_for_palomar",
                "name": "Package for Palomar Registry",
                "description": "Generate a standalone Palomar v0.4 bundle (Challenge.lean, Solution.lean, comparator.json, formalization.yaml) and run Palomar preflight.",
                "tags": ["palomar", "packaging", "preflight"],
                "examples": ["Package campaign nt_demo for Palomar Registry submission."],
            },
            {
                "id": "treeshake_library",
                "name": "Tree-Shake Verified Library",
                "description": "Prune unreachable helper lemmas from Verified_Library.lean using fail-safe BFS tree-shaking.",
                "tags": ["treeshake", "lean4", "maintenance"],
                "examples": ["Tree-shake Verified_Library.lean for campaign nt_demo."],
            },
        ],
    }


def _jsonrpc_ok(req_id: Any, result: Dict[str, Any]) -> JSONResponse:
    return JSONResponse(status_code=200, content={"jsonrpc": "2.0", "id": req_id, "result": result})


def _jsonrpc_err(req_id: Any, code: int, message: str, *, status_code: int = 200, data: Any = None) -> JSONResponse:
    err: Dict[str, Any] = {"code": code, "message": message}
    if data is not None:
        err["data"] = data
    return JSONResponse(status_code=status_code, content={"jsonrpc": "2.0", "id": req_id, "error": err})


class A2AService:
    """Handles A2A JSON-RPC 2.0 requests (`message/send`, `tasks/get`, `tasks/cancel`)."""

    def __init__(
        self,
        *,
        auth: AuthManager,
        db: ProofHarnessDB,
        key_store: UserKeyStore,
        get_user_manager: Callable[[AuthenticatedUser], CampaignManager],
        sync_campaign_record: Callable[[AuthenticatedUser, Dict[str, Any]], None],
        search_palomar: Callable[[str, str, int], Dict[str, Any]],
    ) -> None:
        self.auth = auth
        self.db = db
        self.key_store = key_store
        self.get_user_manager = get_user_manager
        self.sync_campaign_record = sync_campaign_record
        self.search_palomar = search_palomar
        self._tasks: Dict[str, Dict[str, Any]] = {}
        self._lock = threading.RLock()

    def _resolve_user(self, request: Request) -> Optional[AuthenticatedUser]:
        auth_hdr = (request.headers.get("authorization") or "").strip()
        if auth_hdr.lower().startswith("bearer "):
            token = auth_hdr[7:].strip()
            if token:
                try:
                    user = self.auth.authenticate_google_credential(token)
                except ValueError:
                    return None
                self.db.upsert_user(
                    sub=user.sub,
                    email=user.email,
                    name=user.name,
                    picture=user.picture,
                    is_admin=user.is_admin,
                )
                return user
        user = self.auth.get_current_user(request)
        if user is not None and self.db.get_user(user.sub) is None:
            self.db.upsert_user(
                sub=user.sub,
                email=user.email,
                name=user.name,
                picture=user.picture,
                is_admin=user.is_admin,
            )
        return user

    def _extract_ephemeral_byok(
        self,
        request: Request,
        params: Dict[str, Any],
        user_sub: str,
        default_tier: str = "medium",
    ) -> Tuple[str, Dict[str, Dict[str, str]]]:
        """Merges per-request ephemeral BYOK headers/metadata on top of saved tier config (never persisted)."""
        meta = params.get("metadata") if isinstance(params.get("metadata"), dict) else {}
        msg = params.get("message") if isinstance(params.get("message"), dict) else {}
        msg_meta = msg.get("metadata") if isinstance(msg.get("metadata"), dict) else {}

        tier_raw = (
            request.headers.get("x-tier")
            or meta.get("tier")
            or msg_meta.get("tier")
            or default_tier
        )
        tier = str(tier_raw).strip().lower()
        if tier not in TIERS:
            tier = default_tier if default_tier in TIERS else "medium"

        creds = copy.deepcopy(self.key_store.get_tier_credentials(user_sub, tier))

        # Apply structured metadata.byok overrides in memory
        byok_meta = meta.get("byok") or msg_meta.get("byok")
        if isinstance(byok_meta, dict):
            for role in ("prover", "synthesizer", "auditor"):
                rc = byok_meta.get(role)
                if isinstance(rc, dict):
                    for field in ("base_url", "model", "api_key"):
                        if rc.get(field) is not None and str(rc[field]).strip():
                            creds[role][field] = str(rc[field]).strip()

        # Apply HTTP header overrides in memory (highest precedence)
        header_map = (
            ("prover", "x-prover-api-key", "x-prover-base-url", "x-prover-model"),
            ("synthesizer", "x-synthesizer-api-key", "x-synthesizer-base-url", "x-synthesizer-model"),
            ("auditor", "x-auditor-api-key", "x-auditor-base-url", "x-auditor-model"),
        )
        for role, h_key, h_url, h_model in header_map:
            if request.headers.get(h_key):
                creds[role]["api_key"] = request.headers[h_key].strip()
            if request.headers.get(h_url):
                creds[role]["base_url"] = request.headers[h_url].strip()
            if request.headers.get(h_model):
                creds[role]["model"] = request.headers[h_model].strip()

        return tier, creds

    def _extract_action_and_payload(self, params: Dict[str, Any]) -> Tuple[str, Dict[str, Any], str]:
        msg = params.get("message") if isinstance(params.get("message"), dict) else {}
        parts = msg.get("parts") if isinstance(msg.get("parts"), list) else []
        meta = params.get("metadata") if isinstance(params.get("metadata"), dict) else {}

        data_payload: Dict[str, Any] = {}
        text_chunks: List[str] = []
        for p in parts:
            if not isinstance(p, dict):
                continue
            ptype = p.get("type") or p.get("kind") or ""
            if ptype == "data" and isinstance(p.get("data"), dict):
                data_payload.update(p["data"])
            elif ptype == "text" and isinstance(p.get("text"), str):
                text_chunks.append(p["text"].strip())
            elif "text" in p and isinstance(p["text"], str):
                text_chunks.append(p["text"].strip())

        raw_text = "\n".join(t for t in text_chunks if t).strip()
        if not data_payload and raw_text.startswith("{") and raw_text.endswith("}"):
            try:
                parsed = json.loads(raw_text)
                if isinstance(parsed, dict):
                    data_payload.update(parsed)
            except Exception:
                pass

        action = str(data_payload.get("action") or meta.get("action") or "").strip().lower()
        if not action:
            low = raw_text.lower()
            if "palomar" in low and ("package" in low or "bundle" in low or "preflight" in low):
                action = "package_for_palomar"
            elif "palomar" in low or "search" in low:
                action = "search_palomar"
            elif "steer" in low or "directive" in low:
                action = "steer_campaign"
            elif "treeshake" in low or "tree-shake" in low or "prune" in low:
                action = "treeshake_library"
            elif "prove" in low or "start" in low or "launch" in low:
                action = "prove_lean_campaign"
            else:
                action = "proof_pulse_status"

        return action, data_payload, raw_text

    def handle_rpc(self, request: Request, body: Dict[str, Any]) -> JSONResponse:
        if not isinstance(body, dict) or body.get("jsonrpc") != "2.0":
            return _jsonrpc_err(None, -32600, "Invalid Request: expected JSON-RPC 2.0 object.", status_code=400)

        req_id = body.get("id")
        method = str(body.get("method") or "").strip()
        params = body.get("params") if isinstance(body.get("params"), dict) else {}

        user = self._resolve_user(request)
        if user is None:
            return _jsonrpc_err(
                req_id,
                -32001,
                "Authentication required. Provide Authorization: Bearer <google_id_token> or session cookie.",
                status_code=401,
            )

        if method == "tasks/get":
            return self._handle_tasks_get(req_id, params, user)
        if method == "tasks/cancel":
            return self._handle_tasks_cancel(req_id, params, user)
        if method == "message/send":
            return self._handle_message_send(req_id, request, params, user)
        return _jsonrpc_err(req_id, -32601, f"Method not found: {method!r}")

    def _handle_tasks_get(self, req_id: Any, params: Dict[str, Any], user: AuthenticatedUser) -> JSONResponse:
        task_id = str(params.get("id") or "").strip()
        with self._lock:
            task = self._tasks.get(task_id)
        if task is None or task.get("_owner_sub") != user.sub:
            return _jsonrpc_err(req_id, -32004, f"Task not found: {task_id!r}")
        out = {k: v for k, v in task.items() if not k.startswith("_")}
        return _jsonrpc_ok(req_id, out)

    def _handle_tasks_cancel(self, req_id: Any, params: Dict[str, Any], user: AuthenticatedUser) -> JSONResponse:
        task_id = str(params.get("id") or "").strip()
        with self._lock:
            task = self._tasks.get(task_id)
        if task is None or task.get("_owner_sub") != user.sub:
            return _jsonrpc_err(req_id, -32004, f"Task not found: {task_id!r}")

        cid = task.get("_campaign_id")
        if cid:
            mgr = self.get_user_manager(user)
            try:
                mgr.stop_campaign(cid)
            except Exception:
                pass
        with self._lock:
            task["status"] = {"state": "canceled", "timestamp": _utc_now()}
            out = {k: v for k, v in task.items() if not k.startswith("_")}
        return _jsonrpc_ok(req_id, out)

    def _handle_message_send(
        self,
        req_id: Any,
        request: Request,
        params: Dict[str, Any],
        user: AuthenticatedUser,
    ) -> JSONResponse:
        action, payload, raw_text = self._extract_action_and_payload(params)
        mgr = self.get_user_manager(user)
        task_id = str(params.get("id") or f"task_{uuid.uuid4().hex[:12]}")
        context_id = str(params.get("contextId") or f"ctx_{user.user_dir_id}")
        linked_cid: Optional[str] = None
        state = "completed"

        try:
            if action == "search_palomar":
                query = str(payload.get("query") or payload.get("q") or raw_text).strip()
                trust = str(payload.get("trust") or "high")
                limit = int(payload.get("limit") or 10)
                result_data = self.search_palomar(query, trust, limit)
                summary = f"Found {result_data.get('count', 0)} Palomar Registry match(es) for {query!r}."

            elif action == "proof_pulse_status":
                cid = str(payload.get("campaign_id") or "").strip()
                if cid:
                    camp = mgr.get_campaign(cid)
                    self.sync_campaign_record(user, camp)
                    linked_cid = cid
                    result_data = camp
                    m = camp.get("metrics") or {}
                    summary = (
                        f"Campaign '{cid}': status={camp['status']}, cycle={camp['cycle']}/{camp['max_cycles']}, "
                        f"phase={camp['phase']}, closed={m.get('closed_targets', 0)}/{m.get('total_targets', 0)}."
                    )
                else:
                    camps = mgr.list_campaigns()
                    result_data = {"campaigns": camps, "count": len(camps)}
                    summary = f"{len(camps)} campaign(s) in user workspace."

            elif action == "steer_campaign":
                cid = str(payload.get("campaign_id") or "").strip()
                directive = str(payload.get("directive") or raw_text).strip()
                if not cid:
                    raise ValueError("steer_campaign requires `campaign_id`.")
                res = mgr.append_steering_directive(
                    cid,
                    directive,
                    author=user.email or user.name,
                    label=str(payload.get("label") or "A2A Expert Directive"),
                )
                linked_cid = cid
                result_data = res
                summary = f"Injected steering directive into '{cid}' (backup={res.get('backup_id')})."

            elif action == "package_for_palomar":
                cid = str(payload.get("campaign_id") or "").strip()
                if not cid:
                    raise ValueError("package_for_palomar requires `campaign_id`.")
                camp = mgr.get_campaign(cid)
                res = package_palomar_bundle(
                    Path(camp["work_dir"]),
                    campaign_id=cid,
                    campaign_name=camp["name"],
                    author_name=user.name or user.email or "Proof-Harness Author",
                    author_email=user.email,
                    validate_live_schema=bool(payload.get("validate_live_schema", False)),
                )
                linked_cid = cid
                result_data = res
                pf = res.get("preflight") or {}
                summary = f"Palomar package for '{cid}': ok={pf.get('ok')}, errors={pf.get('error_count', 0)}."

            elif action == "treeshake_library":
                cid = str(payload.get("campaign_id") or "").strip()
                if not cid:
                    raise ValueError("treeshake_library requires `campaign_id`.")
                res = mgr.run_treeshake(
                    cid,
                    min_pruned_lines=int(payload.get("min_pruned_lines", 0)),
                    verify_lean=bool(payload.get("verify_lean", False)),
                )
                linked_cid = cid
                result_data = res
                summary = f"Tree-shake '{cid}': replaced={res.get('replaced')}, pruned={res.get('pruned_decls', 0)} decls."

            elif action == "prove_lean_campaign":
                cid = str(payload.get("campaign_id") or "").strip()
                dry_run = bool(payload.get("dry_run", False))
                if payload.get("challenge_lean"):
                    tier_req = str(payload.get("tier") or request.headers.get("x-tier") or "medium")
                    created = mgr.create_campaign(
                        name=str(payload.get("name") or cid or "A2A Lean Campaign"),
                        campaign_id=cid or None,
                        challenge_lean=str(payload["challenge_lean"]),
                        steering_guidance=payload.get("steering_guidance"),
                        config_overrides={
                            "backend_mode": str(payload.get("backend_mode") or ("mock" if dry_run else "lean_loop")),
                            "supervisor": {
                                "tier": tier_req if tier_req in TIERS else "medium",
                                "cycles": int(payload.get("cycles") or 2),
                                "max_rss_gb": min(float(payload.get("max_rss_gb") or 16.0), 16.0),
                            },
                        },
                    )
                    cid = created["campaign_id"]
                    self.sync_campaign_record(user, created)
                if not cid:
                    raise ValueError("prove_lean_campaign requires `campaign_id` or `challenge_lean`.")

                camp = mgr.get_campaign(cid)
                camp_tier = str((camp.get("config") or {}).get("supervisor", {}).get("tier") or "medium")
                _, byok_creds = self._extract_ephemeral_byok(request, params, user.sub, default_tier=camp_tier)
                start_res = mgr.start_campaign(
                    cid,
                    dry_run=dry_run,
                    byok_tier_config=byok_creds,
                    enforce_byok=True,
                    is_admin=user.is_admin,
                    max_active_campaigns=1,
                    max_rss_cap_gb=16.0,
                )
                if isinstance(start_res.get("campaign"), dict):
                    self.sync_campaign_record(user, start_res["campaign"])
                linked_cid = cid
                state = "working" if start_res.get("started") else "completed"
                result_data = start_res
                summary = f"Started campaign '{cid}' (dry_run={dry_run}, pid={start_res.get('pid')})."

            else:
                return _jsonrpc_err(req_id, -32602, f"Unsupported A2A action: {action!r}")

        except ConcurrencyLimitError as exc:
            return _jsonrpc_err(req_id, -32029, str(exc))
        except FileNotFoundError as exc:
            return _jsonrpc_err(req_id, -32004, str(exc))
        except ValueError as exc:
            return _jsonrpc_err(req_id, -32602, str(exc))

        task_record: Dict[str, Any] = {
            "_owner_sub": user.sub,
            "_campaign_id": linked_cid,
            "id": task_id,
            "contextId": context_id,
            "status": {"state": state, "timestamp": _utc_now()},
            "artifacts": [
                {
                    "name": action,
                    "parts": [
                        {"type": "text", "text": summary},
                        {"type": "data", "data": result_data},
                    ],
                }
            ],
        }
        with self._lock:
            self._tasks[task_id] = task_record
            public_task = {k: v for k, v in task_record.items() if not k.startswith("_")}
        return _jsonrpc_ok(req_id, public_task)
