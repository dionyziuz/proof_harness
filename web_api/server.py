#!/usr/bin/env python3
"""FastAPI REST + SSE Backend for Proof-Harness Self-Hostable Web UI.

Serves `web_ui/index.html` at `/` and exposes campaign lifecycle, preflight,
tree-shaking, steering editor, and live SSE log streaming endpoints under `/api/`.
"""

from __future__ import annotations

import asyncio
import json
import os
from pathlib import Path
import sys
from typing import Any, AsyncIterator, Dict, Optional

from fastapi import FastAPI, HTTPException, Query
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import HTMLResponse, StreamingResponse
from pydantic import BaseModel, Field

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from core_engine.campaign_runner import CampaignManager

WEB_UI_INDEX = PROJECT_ROOT / "web_ui" / "index.html"


# ---------------------------------------------------------------------------
# Request Schemas
# ---------------------------------------------------------------------------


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
    stall_threshold: int = 3
    allow_overtime: bool = True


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


class StartRequest(BaseModel):
    dry_run: bool = False


class PreflightRequest(BaseModel):
    skip_lean: bool = False
    timeout: float = 180.0


class TreeshakeRequest(BaseModel):
    min_pruned_lines: int = 0
    verify_lean: bool = True
    recent_cycles: int = 3


class SteeringUpdateRequest(BaseModel):
    content: str


# ---------------------------------------------------------------------------
# App Factory
# ---------------------------------------------------------------------------


def create_app(
    manager: Optional[CampaignManager] = None,
    ui_index_path: Optional[Path] = None,
) -> FastAPI:
    """Builds the FastAPI application wired to a `CampaignManager`."""
    mgr = manager or CampaignManager()
    index_path = Path(ui_index_path or WEB_UI_INDEX)

    application = FastAPI(
        title="Proof-Harness Autonomous Proving API",
        description="Self-hostable REST + SSE API for configurable Lean 4 autonomous proving campaigns.",
        version="1.0.0",
    )
    application.state.manager = mgr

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

    @application.get("/api/health")
    async def api_health() -> Dict[str, Any]:
        return mgr.get_system_health()

    @application.get("/api/campaigns")
    async def api_list_campaigns() -> Dict[str, Any]:
        campaigns = mgr.list_campaigns()
        return {"campaigns": campaigns, "count": len(campaigns)}

    @application.get("/api/campaigns/{campaign_id}")
    async def api_get_campaign(campaign_id: str) -> Dict[str, Any]:
        try:
            return mgr.get_campaign(campaign_id)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns", status_code=201)
    async def api_create_campaign(req: CreateCampaignRequest) -> Dict[str, Any]:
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
            overrides["supervisor"] = req.supervisor.model_dump()

        try:
            return mgr.create_campaign(
                name=req.name,
                campaign_id=req.campaign_id,
                description=req.description,
                challenge_lean=req.challenge_lean,
                test_lemmas_lean=req.test_lemmas_lean,
                steering_guidance=req.steering_guidance,
                config_overrides=overrides,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc

    @application.post("/api/campaigns/from-example", status_code=201)
    async def api_create_from_example(
        req: Optional[FromExampleRequest] = None,
    ) -> Dict[str, Any]:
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
            overrides["supervisor"] = body.supervisor.model_dump()

        try:
            return mgr.create_from_example(
                example_name=body.example_name,
                campaign_id=body.campaign_id,
                config_overrides=overrides or None,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/preflight")
    async def api_preflight_campaign(
        campaign_id: str,
        req: Optional[PreflightRequest] = None,
    ) -> Dict[str, Any]:
        body = req or PreflightRequest()
        try:
            return await asyncio.to_thread(
                mgr.run_preflight,
                campaign_id,
                skip_lean=body.skip_lean,
                timeout=body.timeout,
            )
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/start")
    async def api_start_campaign(
        campaign_id: str,
        req: Optional[StartRequest] = None,
    ) -> Dict[str, Any]:
        body = req or StartRequest()
        try:
            return mgr.start_campaign(campaign_id, dry_run=body.dry_run)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/stop")
    async def api_stop_campaign(campaign_id: str) -> Dict[str, Any]:
        try:
            return await asyncio.to_thread(mgr.stop_campaign, campaign_id)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.post("/api/campaigns/{campaign_id}/treeshake")
    async def api_treeshake_campaign(
        campaign_id: str,
        req: Optional[TreeshakeRequest] = None,
    ) -> Dict[str, Any]:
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

    @application.get("/api/campaigns/{campaign_id}/steering")
    async def api_get_steering(campaign_id: str) -> Dict[str, Any]:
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
    ) -> Dict[str, Any]:
        try:
            return mgr.write_steering(campaign_id, req.content)
        except ValueError as exc:
            raise HTTPException(status_code=400, detail=str(exc)) from exc
        except FileNotFoundError as exc:
            raise HTTPException(status_code=404, detail=str(exc)) from exc

    @application.get("/api/campaigns/{campaign_id}/logs")
    async def api_get_logs(
        campaign_id: str,
        tail: int = Query(default=200, ge=1, le=5000),
    ) -> Dict[str, Any]:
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
    ) -> StreamingResponse:
        # Validate campaign exists before opening stream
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
                    "metrics": camp["metrics"],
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
