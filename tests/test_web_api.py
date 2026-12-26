"""Tests for core_engine/campaign_runner.py, web_api/server.py, and examples/number_theory_demo."""

from __future__ import annotations

import json
from pathlib import Path
import time

from fastapi.testclient import TestClient
import pytest

from core_engine.campaign_runner import (
    CampaignConfig,
    CampaignManager,
    EndpointConfig,
    SupervisorPolicy,
)
from web_api.server import create_app


@pytest.fixture()
def isolated_client(tmp_path: Path):
    mgr = CampaignManager(campaigns_root=tmp_path / "campaigns")
    app = create_app(manager=mgr)
    client = TestClient(app)
    yield client, mgr
    # Ensure no background processes linger
    for c in mgr.list_campaigns():
        if c.get("running"):
            mgr.stop_campaign(c["campaign_id"])


def test_campaign_config_json_and_yaml_roundtrip(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("MY_PROVER_KEY", "secret-test-val")
    cfg = CampaignConfig(
        campaign_id="demo_cfg",
        name="Demo Config",
        prover=EndpointConfig(
            base_url="http://localhost:8000/v1",
            api_key_env="MY_PROVER_KEY",
            model="qwen-local",
        ),
        supervisor=SupervisorPolicy(tier="high", cycles=7, stall_threshold=2),
        backend_mode="mock",
    )
    assert cfg.prover.resolve_api_key() == "secret-test-val"

    json_path = cfg.save(tmp_path / "campaign.json")
    raw_json = json_path.read_text(encoding="utf-8")
    assert "secret-test-val" not in raw_json  # never persist raw secret keys
    loaded_json = CampaignConfig.load(json_path)
    assert loaded_json.campaign_id == "demo_cfg"
    assert loaded_json.supervisor.tier == "high"
    assert loaded_json.supervisor.cycles == 7
    assert loaded_json.prover.model == "qwen-local"

    yaml_path = cfg.save(tmp_path / "campaign.yaml")
    loaded_yaml = CampaignConfig.load(yaml_path)
    assert loaded_yaml.name == "Demo Config"
    assert loaded_yaml.supervisor.stall_threshold == 2


def test_ui_and_health_endpoints(isolated_client) -> None:
    client, _ = isolated_client
    r_ui = client.get("/")
    assert r_ui.status_code == 200
    assert "Proof-Harness Studio" in r_ui.text
    assert "Load Number Theory Example" in r_ui.text

    r_health = client.get("/api/health")
    assert r_health.status_code == 200
    h = r_health.json()
    assert h["status"] == "ok"
    assert "ram_total_gb" in h
    assert "ram_available_gb" in h
    assert "validator_present" in h
    assert h["active_campaigns"] == 0
    assert h["total_campaigns"] == 0


def test_create_campaign_and_steering_roundtrip(isolated_client) -> None:
    client, mgr = isolated_client
    payload = {
        "name": "Custom Parity Theorem",
        "campaign_id": "custom_parity",
        "challenge_lean": (
            "import Mathlib\n\n"
            "theorem target_even_add (n : ℕ) : Even (n + n) := by\n"
            "  sorry\n"
        ),
        "test_lemmas_lean": "lemma test_zero_even : Even (0 + 0) := by decide\n",
        "steering_guidance": "# Initial Steering\nUse `even_add`.\n",
        "backend_mode": "mock",
        "supervisor": {"tier": "low", "cycles": 2, "max_rss_gb": 12.0},
    }
    r_create = client.post("/api/campaigns", json=payload)
    assert r_create.status_code == 201
    camp = r_create.json()
    assert camp["campaign_id"] == "custom_parity"
    assert camp["metrics"]["total_targets"] == 1
    assert camp["config"]["supervisor"]["tier"] == "low"

    # Verify task_bundle synced for preflight_challenge.py
    work_dir = mgr.campaigns_root / "custom_parity"
    assert (work_dir / "task_bundle" / "Challenge.lean").is_file()
    assert (work_dir / "task_bundle" / "manifest.json").is_file()
    assert (work_dir / "task_bundle" / "custom_bundle.json").is_file()

    r_list = client.get("/api/campaigns")
    assert r_list.status_code == 200
    assert r_list.json()["count"] == 1

    r_get_st = client.get("/api/campaigns/custom_parity/steering")
    assert r_get_st.status_code == 200
    assert "Initial Steering" in r_get_st.json()["content"]

    r_put_st = client.put(
        "/api/campaigns/custom_parity/steering",
        json={"content": "# Updated Steering\nPrioritize target_even_add.\n"},
    )
    assert r_put_st.status_code == 200
    assert "Updated Steering" in client.get("/api/campaigns/custom_parity/steering").json()["content"]


def test_from_example_preflight_dry_run_stream_and_treeshake(isolated_client) -> None:
    client, mgr = isolated_client

    # 1. Clone public number_theory_demo example
    r_ex = client.post(
        "/api/campaigns/from-example",
        json={
            "example_name": "number_theory_demo",
            "campaign_id": "nt_demo_test",
            "backend_mode": "mock",
            "supervisor": {"tier": "medium", "cycles": 2, "stall_threshold": 2},
        },
    )
    assert r_ex.status_code == 201
    camp = r_ex.json()
    assert camp["campaign_id"] == "nt_demo_test"
    assert camp["has_test_lemmas"] is True
    assert camp["metrics"]["total_targets"] == 3
    assert "target_carmichael_561" in camp["metrics"]["target_names"]

    # 2. Preflight (skip_lean=True for fast unit test; real Lean check covered separately)
    r_pf = client.post("/api/campaigns/nt_demo_test/preflight", json={"skip_lean": True})
    assert r_pf.status_code == 200
    pf = r_pf.json()
    assert pf["ok"] is True
    assert any(c["name"] == "test_lemmas" and c["ok"] for c in pf["checks"])

    # 3. Start dry-run campaign & wait briefly for completion
    r_start = client.post("/api/campaigns/nt_demo_test/start", json={"dry_run": True})
    assert r_start.status_code == 200
    assert r_start.json()["started"] is True

    deadline = time.time() + 10.0
    while time.time() < deadline:
        st = client.get("/api/campaigns/nt_demo_test").json()
        if not st["running"] and st["status"] == "completed":
            break
        time.sleep(0.1)

    st_final = client.get("/api/campaigns/nt_demo_test").json()
    assert st_final["status"] == "completed"
    assert st_final["cycle"] == 2
    assert st_final["metrics"]["verified_decls"] >= 1

    # 4. Logs + Strategic Synthesis
    r_logs = client.get("/api/campaigns/nt_demo_test/logs?tail=100")
    assert r_logs.status_code == 200
    logs_data = r_logs.json()
    assert any("MockRunner" in line for line in logs_data["lines"])
    assert "Strategic Synthesis" in logs_data["synthesis"]

    # 5. SSE Stream (single event)
    r_sse = client.get("/api/campaigns/nt_demo_test/stream?max_events=1&poll_interval=0.05")
    assert r_sse.status_code == 200
    assert "text/event-stream" in r_sse.headers["content-type"]
    data_lines = [ln for ln in r_sse.text.splitlines() if ln.startswith("data: ")]
    assert len(data_lines) == 1
    sse_payload = json.loads(data_lines[0][len("data: "):])
    assert sse_payload["campaign_id"] == "nt_demo_test"

    # 6. Stop endpoint is safe/idempotent
    r_stop = client.post("/api/campaigns/nt_demo_test/stop")
    assert r_stop.status_code == 200

    # 7. On-demand Tree-Shake (inject a kept target + dead lemma, verify dead lemma pruned)
    lib_path = mgr.campaigns_root / "nt_demo_test" / "Verified_Library.lean"
    lib_path.write_text(
        "import Mathlib\n\n"
        "lemma dead_unused_helper : 2 + 2 = 4 := by rfl\n\n"
        "lemma target_carmichael_561_helper : 1 + 1 = 2 := by rfl\n\n"
        "theorem target_carmichael_561 : 1 + 1 = 2 := target_carmichael_561_helper\n",
        encoding="utf-8",
    )
    r_ts = client.post(
        "/api/campaigns/nt_demo_test/treeshake",
        json={"min_pruned_lines": 1, "verify_lean": False},
    )
    assert r_ts.status_code == 200
    ts = r_ts.json()
    assert ts["replaced"] is True
    assert "dead_unused_helper" in ts["pruned_names"]
    assert "dead_unused_helper" not in lib_path.read_text(encoding="utf-8")


def test_invalid_and_missing_campaign_errors(isolated_client) -> None:
    client, _ = isolated_client
    assert client.get("/api/campaigns/does_not_exist").status_code == 404
    assert client.get("/api/campaigns/bad..id/logs").status_code == 400
    assert client.post("/api/campaigns/does_not_exist/stop").status_code == 404
