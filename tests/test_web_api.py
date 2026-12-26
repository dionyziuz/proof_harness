"""Tests for core_engine/campaign_runner.py, web_api/auth.py, web_api/byok.py, and web_api/server.py."""

from __future__ import annotations

import json
import os
from pathlib import Path
import stat
import time
from typing import Any, Dict

from fastapi.testclient import TestClient
import pytest

from core_engine.campaign_runner import (
    CampaignConfig,
    CampaignManager,
    EndpointConfig,
    SupervisorPolicy,
)
from web_api.auth import AuthManager, user_dir_id_for_sub
from web_api.byok import UserKeyStore
from web_api.db import ProofHarnessDB
from web_api.server import create_app


@pytest.fixture()
def isolated_client(tmp_path: Path):
    """Local dev bypass (`disable_auth=True`) client for campaign lifecycle tests."""
    mgr = CampaignManager(campaigns_root=tmp_path / "campaigns")
    db = ProofHarnessDB(db_path=tmp_path / "proof_harness.db")
    auth = AuthManager(disable_auth=True, session_secret="test-session-secret")
    key_store = UserKeyStore(db=db, key_secret="test-key-secret")
    app = create_app(manager=mgr, auth_manager=auth, key_store=key_store, db=db)
    client = TestClient(app)
    dev_root = mgr.campaigns_root / "users" / user_dir_id_for_sub("local-dev-user")
    yield client, mgr, dev_root
    app.state.stop_all_managed()


@pytest.fixture()
def auth_app_factory(tmp_path: Path):
    """Factory producing an auth-enforced app with injectable Google token verifier + SQLite DB."""
    valid_tokens: Dict[str, Dict[str, Any]] = {
        "valid-token-alice": {
            "sub": "google-sub-alice-111",
            "email": "alice@example.com",
            "name": "Alice Mathematician",
            "picture": "https://example.com/alice.png",
        },
        "valid-token-bob": {
            "sub": "google-sub-bob-222",
            "email": "bob@example.com",
            "name": "Bob Prover",
            "picture": "",
        },
    }

    def fake_verifier(credential: str, expected_client_id: str) -> Dict[str, Any]:
        assert expected_client_id == "test-google-client-id.apps.googleusercontent.com"
        if credential not in valid_tokens:
            raise ValueError("Invalid Google ID token.")
        return dict(valid_tokens[credential])

    mgr = CampaignManager(campaigns_root=tmp_path / "auth_campaigns")
    db = ProofHarnessDB(db_path=tmp_path / "auth_proof_harness.db")
    auth = AuthManager(
        google_client_id="test-google-client-id.apps.googleusercontent.com",
        disable_auth=False,
        session_secret="super-secret-hmac-key-for-tests",
        token_verifier=fake_verifier,
    )
    key_store = UserKeyStore(db=db, key_secret="server-encryption-secret-for-tests")
    app = create_app(manager=mgr, auth_manager=auth, key_store=key_store, db=db)
    yield app, mgr, key_store, db
    app.state.stop_all_managed()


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
        supervisor=SupervisorPolicy(tier="high", cycles=7, stall_threshold=2, pause_after_cycle=True),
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
    assert loaded_json.supervisor.pause_after_cycle is True
    assert loaded_json.prover.model == "qwen-local"

    yaml_path = cfg.save(tmp_path / "campaign.yaml")
    loaded_yaml = CampaignConfig.load(yaml_path)
    assert loaded_yaml.name == "Demo Config"
    assert loaded_yaml.supervisor.stall_threshold == 2


def test_ui_and_health_endpoints(isolated_client) -> None:
    client, _, _ = isolated_client
    r_ui = client.get("/")
    assert r_ui.status_code == 200
    assert "Proof-Harness Studio" in r_ui.text
    assert "Load Number Theory Example" in r_ui.text
    assert "https://accounts.google.com/gsi/client" in r_ui.text
    assert "Human-Expert Steering Studio" in r_ui.text
    assert "BYOK Tier Configuration" in r_ui.text
    assert "warm-dark" in r_ui.text
    assert "warm-light" in r_ui.text
    assert "Steer the next cycle..." in r_ui.text
    assert "Proof Pulse" in r_ui.text

    r_health = client.get("/api/health")
    assert r_health.status_code == 200
    h = r_health.json()
    assert h["status"] == "ok"
    assert "ram_total_gb" in h
    assert "ram_available_gb" in h
    assert "validator_present" in h
    assert h["active_campaigns"] == 0
    assert h["total_campaigns"] == 0


def test_google_auth_and_cross_user_isolation(auth_app_factory) -> None:
    app, mgr, _, db = auth_app_factory
    assert db.journal_mode() == "wal"
    assert stat.S_IMODE(os.stat(db.db_path).st_mode) == 0o600
    client_anon = TestClient(app)

    # 1. Auth config advertises Google Client ID & auth_required=True
    cfg_resp = client_anon.get("/api/auth/config")
    assert cfg_resp.status_code == 200
    assert cfg_resp.json() == {
        "google_client_id": "test-google-client-id.apps.googleusercontent.com",
        "auth_required": True,
    }

    # 2. Unauthenticated requests to protected endpoints -> 401
    assert client_anon.get("/api/campaigns").status_code == 401
    assert client_anon.get("/api/keys").status_code == 401
    assert client_anon.post("/api/campaigns/from-example", json={}).status_code == 401
    assert client_anon.get("/api/auth/me").json()["authenticated"] is False

    # 3. Invalid Google credential -> 401
    bad_login = client_anon.post("/api/auth/google", json={"credential": "bad-token"})
    assert bad_login.status_code == 401

    # 4. Valid Google credential for Alice -> sets HttpOnly SameSite=Lax cookie + 200
    client_alice = TestClient(app)
    ok_alice = client_alice.post("/api/auth/google", json={"credential": "valid-token-alice"})
    assert ok_alice.status_code == 200
    assert ok_alice.json()["authenticated"] is True
    assert ok_alice.json()["user"]["email"] == "alice@example.com"
    set_cookie_hdr = ok_alice.headers.get("set-cookie", "").lower()
    assert "ph_session=" in set_cookie_hdr
    assert "httponly" in set_cookie_hdr
    assert "samesite=lax" in set_cookie_hdr

    me_alice = client_alice.get("/api/auth/me")
    assert me_alice.status_code == 200
    assert me_alice.json()["authenticated"] is True
    assert me_alice.json()["user"]["sub"] == "google-sub-alice-111"

    # Alice creates a campaign -> stored strictly under users/<sha256(sub)[:16]>/ and recorded in SQLite
    r_create = client_alice.post(
        "/api/campaigns",
        json={
            "name": "Alice Secret Theorem",
            "campaign_id": "alice_thm",
            "challenge_lean": "import Mathlib\ntheorem alice_t : 1 = 1 := by sorry\n",
            "backend_mode": "mock",
        },
    )
    assert r_create.status_code == 201
    alice_dir = mgr.campaigns_root / "users" / user_dir_id_for_sub("google-sub-alice-111") / "alice_thm"
    assert alice_dir.is_dir()

    # Verify SQLite `users` and `campaigns` tables persisted Alice's account & ownership
    alice_row = db.get_user("google-sub-alice-111")
    assert alice_row is not None
    assert alice_row["email"] == "alice@example.com"
    assert alice_row["last_login_at"]
    camp_row = db.get_campaign("google-sub-alice-111", "alice_thm")
    assert camp_row is not None
    assert camp_row["name"] == "Alice Secret Theorem"
    assert db.get_campaign("google-sub-bob-222", "alice_thm") is None

    # 5. Bob signs in -> sees 0 campaigns, gets 404 on Alice's campaign!
    client_bob = TestClient(app)
    ok_bob = client_bob.post("/api/auth/google", json={"credential": "valid-token-bob"})
    assert ok_bob.status_code == 200
    assert client_bob.get("/api/campaigns").json()["count"] == 0
    assert client_bob.get("/api/campaigns/alice_thm").status_code == 404
    assert client_bob.get("/api/campaigns/alice_thm/steering").status_code == 404
    assert client_bob.post("/api/campaigns/alice_thm/start", json={"dry_run": True}).status_code == 404

    # 6. Logout clears session cookie -> subsequent protected call returns 401
    assert client_alice.post("/api/auth/logout").status_code == 200
    assert client_alice.get("/api/campaigns").status_code == 401


def test_byok_masking_encryption_permissions_and_enforcement(
    auth_app_factory,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    app, mgr, _, db = auth_app_factory
    # Simulate host having personal keys in environment — user campaigns MUST NEVER use them!
    monkeypatch.setenv("OPENAI_API_KEY", "sk-host-personal-secret-do-not-use")
    monkeypatch.setenv("PROVER_API_KEY", "sk-host-prover-secret-do-not-use")

    client_alice = TestClient(app)
    assert client_alice.post("/api/auth/google", json={"credential": "valid-token-alice"}).status_code == 200

    # Initial GET /api/keys returns all 3 tiers with has_key=False and never raw api_key
    r0 = client_alice.get("/api/keys")
    assert r0.status_code == 200
    data0 = r0.json()
    assert set(data0["tiers"].keys()) == {"low", "medium", "high"}
    assert data0["tiers"]["high"]["prover"]["has_key"] is False
    assert "api_key" not in data0["tiers"]["high"]["prover"]

    # Create a real lean_loop campaign on tier=high with max_rss_gb=64 (must be capped <= 16.0)
    r_c = client_alice.post(
        "/api/campaigns",
        json={
            "name": "BYOK Enforcement Check",
            "campaign_id": "byok_check",
            "challenge_lean": "import Mathlib\ntheorem t_byok : 1 = 1 := by sorry\n",
            "backend_mode": "lean_loop",
            "supervisor": {"tier": "high", "cycles": 1, "max_rss_gb": 64.0},
        },
    )
    assert r_c.status_code == 201
    assert r_c.json()["config"]["supervisor"]["max_rss_gb"] <= 16.0

    # Attempt non-dry-run start without BYOK key -> 400 (even though host env has keys!)
    r_no_key = client_alice.post("/api/campaigns/byok_check/start", json={"dry_run": False})
    assert r_no_key.status_code == 400
    assert "BYOK" in r_no_key.json()["detail"]

    # Save BYOK key for high tier via PUT /api/keys
    raw_secret = "sk-alice-high-secret-9876"
    r_put = client_alice.put(
        "/api/keys",
        json={
            "tiers": {
                "high": {
                    "prover": {
                        "base_url": "https://api.example.com/v1",
                        "model": "custom-prover-v1",
                        "api_key": raw_secret,
                    }
                }
            }
        },
    )
    assert r_put.status_code == 200
    put_body = r_put.json()
    assert raw_secret not in json.dumps(put_body)  # NEVER leak raw key in response
    assert put_body["tiers"]["high"]["prover"]["has_key"] is True
    assert put_body["tiers"]["high"]["prover"]["key_hint"] == "sk-...9876"
    assert put_body["tiers"]["high"]["prover"]["model"] == "custom-prover-v1"

    # Verify SQLite `user_tier_keys` stores encrypted key (never plaintext!) and DB file is 0600
    assert stat.S_IMODE(os.stat(db.db_path).st_mode) == 0o600
    rows = db.list_user_tier_keys("google-sub-alice-111")
    high_prover = [r for r in rows if r["tier"] == "high" and r["role"] == "prover"]
    assert len(high_prover) == 1
    assert raw_secret not in high_prover[0]["encrypted_api_key"]
    assert high_prover[0]["encrypted_api_key"].startswith("enc:v1:")
    assert high_prover[0]["key_hint"] == "sk-...9876"
    assert raw_secret.encode("utf-8") not in db.db_path.read_bytes()

    # Updating only model preserves saved api_key
    r_put2 = client_alice.put(
        "/api/keys",
        json={"high": {"prover": {"model": "custom-prover-v2"}}},
    )
    assert r_put2.status_code == 200
    assert r_put2.json()["tiers"]["high"]["prover"]["has_key"] is True
    assert r_put2.json()["tiers"]["high"]["prover"]["key_hint"] == "sk-...9876"
    assert r_put2.json()["tiers"]["high"]["prover"]["model"] == "custom-prover-v2"

    # Dry-run still works even on another tier without keys
    r_dry = client_alice.post("/api/campaigns/byok_check/start", json={"dry_run": True})
    assert r_dry.status_code == 200
    assert r_dry.json()["started"] is True


def test_steering_history_rollback_directives_checkpoint_and_library_search(isolated_client) -> None:
    client, _, dev_root = isolated_client

    # Create a 2-cycle mock campaign
    r_create = client.post(
        "/api/campaigns",
        json={
            "name": "Human Steering Studio Test",
            "campaign_id": "steer_studio",
            "challenge_lean": (
                "import Mathlib\n\n"
                "theorem target_even_add (n : ℕ) : Even (n + n) := by\n"
                "  sorry\n"
            ),
            "test_lemmas_lean": "lemma test_zero_even : Even (0 + 0) := by decide\n",
            "steering_guidance": "# Initial Guidance v1\nFocus on target_even_add.\n",
            "backend_mode": "mock",
            "supervisor": {"tier": "low", "cycles": 2, "max_rss_gb": 12.0},
        },
    )
    assert r_create.status_code == 201
    work_dir = dev_root / "steer_studio"
    assert (work_dir / "task_bundle" / "Challenge.lean").is_file()

    # 1. Update steering -> creates backup in archive/steering_backups/
    r_put = client.put(
        "/api/campaigns/steer_studio/steering",
        json={"content": "# Guidance v2\nUse `even_add` directly.\n"},
    )
    assert r_put.status_code == 200
    backup_v1 = r_put.json()["backup_id"]
    assert backup_v1 is not None
    assert (work_dir / "archive" / "steering_backups" / backup_v1).is_file()

    # 2. Quick directive injector appends timestamped directive + snapshots v2
    r_dir = client.post(
        "/api/campaigns/steer_studio/steering/directive",
        json={"directive": "Ban wrapper churn on target_even_add.", "label": "Ban Wrapper Churn"},
    )
    assert r_dir.status_code == 200
    dir_content = r_dir.json()["content"]
    assert "Ban Wrapper Churn" in dir_content
    assert "Ban wrapper churn on target_even_add." in dir_content

    # 3. History lists backups newest-first
    r_hist = client.get("/api/campaigns/steer_studio/steering/history")
    assert r_hist.status_code == 200
    hist = r_hist.json()
    assert hist["count"] >= 2
    assert any(b["backup_id"] == backup_v1 for b in hist["backups"])

    # 4. Rollback to v1 restores v1 content
    r_rb = client.post(
        "/api/campaigns/steer_studio/steering/rollback",
        json={"backup_id": backup_v1},
    )
    assert r_rb.status_code == 200
    assert "Initial Guidance v1" in r_rb.json()["content"]
    assert "Initial Guidance v1" in client.get("/api/campaigns/steer_studio/steering").json()["content"]

    # 5. Checkpoint gate: pause after Cycle 1 -> awaiting_human_approval -> approve & resume -> Cycle 2 completes!
    r_cp = client.post("/api/campaigns/steer_studio/checkpoint", json={"pause_after_cycle": True})
    assert r_cp.status_code == 200
    assert r_cp.json()["pause_after_cycle"] is True

    r_start = client.post("/api/campaigns/steer_studio/start", json={"dry_run": True})
    assert r_start.status_code == 200

    deadline = time.time() + 10.0
    st_paused = None
    while time.time() < deadline:
        st_paused = client.get("/api/campaigns/steer_studio").json()
        if st_paused["status"] == "paused" and st_paused["awaiting_human_approval"]:
            break
        time.sleep(0.1)

    assert st_paused is not None
    assert st_paused["status"] == "paused"
    assert st_paused["phase"] == "awaiting_human_approval"
    assert st_paused["awaiting_human_approval"] is True
    assert st_paused["cycle"] == 1
    assert "Proposed Audit Update" in st_paused["proposed_steering"]

    # Approve edited steering & resume with pause_after_cycle=False
    r_app = client.post(
        "/api/campaigns/steer_studio/approve-steering",
        json={
            "approved_steering": "# Human-Approved Steering\nFinish Cycle 2 cleanly.\n",
            "resume": True,
            "pause_after_cycle": False,
        },
    )
    assert r_app.status_code == 200
    assert r_app.json()["approved"] is True
    assert r_app.json()["resumed"] is True

    deadline2 = time.time() + 10.0
    st_done = None
    while time.time() < deadline2:
        st_done = client.get("/api/campaigns/steer_studio").json()
        if not st_done["running"] and st_done["status"] == "completed":
            break
        time.sleep(0.1)

    assert st_done is not None
    assert st_done["status"] == "completed"
    assert st_done["cycle"] == 2
    assert st_done["awaiting_human_approval"] is False
    assert "Human-Approved Steering" in client.get("/api/campaigns/steer_studio/steering").json()["content"]

    # 6. In-browser Verified_Library.lean signature search
    lib_path = work_dir / "Verified_Library.lean"
    lib_path.write_text(
        "import Mathlib\n\n"
        "structure PrimeWitness where\n  p : ℕ\n\n"
        "def is_carmichael_witness (n : ℕ) : Prop := n = 561\n\n"
        "lemma korselt_divisibility_helper (p n : ℕ) : p ∣ n → True := by\n  intro _; trivial\n\n"
        "theorem target_even_add (n : ℕ) : Even (n + n) := by\n  exact even_add_self n\n",
        encoding="utf-8",
    )
    r_search_all = client.get("/api/campaigns/steer_studio/library/search?q=")
    assert r_search_all.status_code == 200
    assert r_search_all.json()["total_matches"] == 4

    r_search_k = client.get("/api/campaigns/steer_studio/library/search?q=korselt")
    assert r_search_k.status_code == 200
    res_k = r_search_k.json()["results"]
    assert len(res_k) == 1
    assert res_k[0]["kind"] == "lemma"
    assert res_k[0]["name"] == "korselt_divisibility_helper"
    assert res_k[0]["line"] > 0
    assert "p ∣ n" in res_k[0]["signature"]


def test_from_example_preflight_dry_run_stream_and_treeshake(isolated_client) -> None:
    client, _, dev_root = isolated_client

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
    assert "awaiting_human_approval" in sse_payload

    # 6. Stop endpoint is safe/idempotent
    r_stop = client.post("/api/campaigns/nt_demo_test/stop")
    assert r_stop.status_code == 200

    # 7. On-demand Tree-Shake (inject a kept target + dead lemma, verify dead lemma pruned)
    lib_path = dev_root / "nt_demo_test" / "Verified_Library.lean"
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
    client, _, _ = isolated_client
    assert client.get("/api/campaigns/does_not_exist").status_code == 404
    assert client.get("/api/campaigns/bad..id/logs").status_code == 400
    assert client.post("/api/campaigns/does_not_exist/stop").status_code == 404
    assert client.get("/api/campaigns/does_not_exist/library/search").status_code == 404
    assert client.post(
        "/api/campaigns/does_not_exist/steering/rollback",
        json={"backup_id": "../evil.md"},
    ).status_code == 404


def test_palomar_preflight_search_package_download_and_mocked_publish(tmp_path: Path) -> None:
    import io
    import zipfile
    from core_engine.palomar_preflight import run_palomar_preflight

    search_calls = []

    def fake_palomar_search(q: str, trust: str, limit: int) -> Dict[str, Any]:
        search_calls.append((q, trust, limit))
        return {
            "query": q,
            "count": 1,
            "entries": [
                {
                    "id": "PALOMAR-2026-12-11-000039",
                    "version": 1,
                    "title": "Erdos Problem #243 — Sylvester Irrationality",
                    "authors": ["Edwin Jongsma"],
                    "license": "MIT",
                    "theorem_names": ["sylvester_lock_in"],
                    "abstract": "Machine-checked Lean 4 proof.",
                    "repository": "dionyziuz/erdos243-palomar",
                    "palomar_url": "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1",
                }
            ],
            "totals": {"results": 1, "projects": 1},
        }

    publish_calls = []

    def fake_github_publish(bundle_dir: Path, **kwargs: Any) -> Dict[str, Any]:
        publish_calls.append((bundle_dir, kwargs))
        assert (bundle_dir / "comparator.json").is_file()
        assert kwargs["github_token"] == "ghp_ephemeral_test_token_never_saved"
        return {
            "repo_url": f"https://github.com/testuser/{kwargs['repo_name']}",
            "commit_sha": "deadbeef1234567890abcdef1234567890abcdef",
            "comparator_config_path": "comparator.json",
            "palomar_submit_url": "https://submit.palomar-registry.org/",
        }

    mgr = CampaignManager(campaigns_root=tmp_path / "palomar_campaigns")
    db = ProofHarnessDB(db_path=tmp_path / "palomar_test.db")
    auth = AuthManager(disable_auth=True, session_secret="palomar-test-secret")
    key_store = UserKeyStore(db=db, key_secret="palomar-key-secret")
    app = create_app(
        manager=mgr,
        auth_manager=auth,
        key_store=key_store,
        db=db,
        palomar_searcher=fake_palomar_search,
        github_publisher=fake_github_publish,
    )
    client = TestClient(app)

    # 1. /api/palomar/search works and returns structured entries
    r_search = client.get("/api/palomar/search?q=sylvester&limit=5")
    assert r_search.status_code == 200
    sdata = r_search.json()
    assert sdata["count"] == 1
    assert sdata["entries"][0]["id"] == "PALOMAR-2026-12-11-000039"
    assert search_calls == [("sylvester", "high", 5)]

    # 2. Create a clean 0-sorry campaign and verify enable_palomar_search defaults True
    r_c = client.post(
        "/api/campaigns",
        json={
            "name": "Even Add Palomar Demo",
            "campaign_id": "even-add-demo",
            "challenge_lean": (
                "import Mathlib\n\n"
                "theorem target_even_add (n : ℕ) : Even (n + n) := by\n"
                "  sorry\n"
            ),
            "backend_mode": "mock",
        },
    )
    assert r_c.status_code == 201
    camp = r_c.json()
    assert camp["config"]["supervisor"]["enable_palomar_search"] is True
    cid = camp["campaign_id"]

    # Write a clean 0-sorry Verified_Library.lean matching Challenge.lean signature
    work_dir = Path(camp["work_dir"])
    (work_dir / "Verified_Library.lean").write_text(
        "import Mathlib\n\n"
        "theorem target_even_add (n : ℕ) : Even (n + n) := by\n"
        "  exact ⟨n, rfl⟩\n",
        encoding="utf-8",
    )

    # 3. Package & run Palomar-only preflight (no paper/ dir required -> 0 errors!)
    r_pkg = client.post(f"/api/campaigns/{cid}/palomar/package", json={"validate_live_schema": False})
    assert r_pkg.status_code == 200
    pkg = r_pkg.json()
    assert pkg["package_name"] == "even_add_demo"  # valid underscore Lean Name (no hyphens!)
    assert pkg["preflight"]["ok"] is True
    assert pkg["preflight"]["error_count"] == 0
    assert pkg["theorem_names"] == ["target_even_add"]

    # Also test palomar_preflight hard gate rejecting `structure` in comparator.json definition_names
    bundle_dir = Path(pkg["bundle_dir"])
    (bundle_dir / "Challenge.lean").write_text(
        "module\n\nimport Mathlib\n\n"
        "structure MyBadStruct where\n  x : ℕ\n\n"
        "theorem target_even_add (n : ℕ) : Even (n + n) := by\n  sorry\n",
        encoding="utf-8",
    )
    comp_data = json.loads((bundle_dir / "comparator.json").read_text(encoding="utf-8"))
    comp_data["definition_names"] = ["MyBadStruct"]
    (bundle_dir / "comparator.json").write_text(json.dumps(comp_data, indent=2), encoding="utf-8")
    bad_pf = run_palomar_preflight(bundle_dir, validate_live_schema=False)
    assert bad_pf["ok"] is False
    assert any("structure" in e for e in bad_pf["errors"])

    # Re-package cleanly for download & publish
    assert client.post(f"/api/campaigns/{cid}/palomar/package").json()["preflight"]["ok"] is True

    # 4. Download .zip archive
    r_zip = client.get(f"/api/campaigns/{cid}/palomar/download")
    assert r_zip.status_code == 200
    assert r_zip.headers["content-type"] == "application/zip"
    with zipfile.ZipFile(io.BytesIO(r_zip.content), "r") as zf:
        names = set(zf.namelist())
        assert {"Challenge.lean", "Solution.lean", "comparator.json", "formalization.yaml", "lakefile.toml", "lake-manifest.json", "lean-toolchain", "README.md", "LICENSE"}.issubset(names)

    # 5. Mocked publish to user's GitHub using ephemeral PAT (verify PAT NEVER stored in SQLite or disk)
    r_pub = client.post(
        f"/api/campaigns/{cid}/palomar/publish",
        json={
            "github_token": "ghp_ephemeral_test_token_never_saved",
            "repo_name": "even-add-palomar",
            "private": False,
        },
    )
    assert r_pub.status_code == 200
    pub = r_pub.json()
    assert pub["repo_url"] == "https://github.com/testuser/even-add-palomar"
    assert pub["commit_sha"] == "deadbeef1234567890abcdef1234567890abcdef"
    assert pub["comparator_config_path"] == "comparator.json"
    assert pub["palomar_submit_url"] == "https://submit.palomar-registry.org/"
    assert len(publish_calls) == 1
    assert b"ghp_ephemeral_test_token_never_saved" not in db.db_path.read_bytes()


def test_a2a_agent_card_and_jsonrpc_endpoints(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("OPENAI_API_KEY", "sk-host-secret-must-never-be-used-by-a2a")

    def fake_verifier(credential: str, expected_client_id: str) -> Dict[str, Any]:
        if credential == "bearer-google-alice":
            return {
                "sub": "google-sub-a2a-alice",
                "email": "alice.a2a@example.com",
                "name": "Alice A2A",
                "picture": "",
            }
        raise ValueError("Invalid token")

    def fake_search(q: str, trust: str, limit: int) -> Dict[str, Any]:
        return {
            "query": q,
            "count": 1,
            "entries": [{"id": "PALOMAR-2026-12-12-000071", "title": "Erdos #257"}],
            "totals": {"results": 1},
        }

    mgr = CampaignManager(campaigns_root=tmp_path / "a2a_campaigns")
    db = ProofHarnessDB(db_path=tmp_path / "a2a_test.db")
    auth = AuthManager(
        google_client_id="a2a-client-id",
        disable_auth=False,
        session_secret="a2a-session-secret",
        token_verifier=fake_verifier,
    )
    key_store = UserKeyStore(db=db, key_secret="a2a-key-secret")
    app = create_app(
        manager=mgr,
        auth_manager=auth,
        key_store=key_store,
        db=db,
        palomar_searcher=fake_search,
    )
    client = TestClient(app)

    # 1. Agent Card discovery (/.well-known/agent.json & /.well-known/agent-card.json)
    for card_path in ("/.well-known/agent.json", "/.well-known/agent-card.json"):
        r_card = client.get(card_path)
        assert r_card.status_code == 200
        card = r_card.json()
        assert card["name"] == "Proof-Harness Lean 4 & Palomar Prover Agent"
        assert card["url"].endswith("/a2a")
        skill_ids = {s["id"] for s in card["skills"]}
        assert {
            "prove_lean_campaign",
            "proof_pulse_status",
            "steer_campaign",
            "search_palomar",
            "package_for_palomar",
            "treeshake_library",
        }.issubset(skill_ids)
        assert "X-Prover-Api-Key" in card["authentication"]["byok_headers"]

    # 2. Unauthenticated POST /a2a -> 401 JSON-RPC error
    r_unauth = client.post(
        "/a2a",
        json={"jsonrpc": "2.0", "id": "1", "method": "message/send", "params": {"message": {"parts": [{"type": "text", "text": "status"}]}}},
    )
    assert r_unauth.status_code == 401
    assert r_unauth.json()["error"]["code"] == -32001

    auth_headers = {"Authorization": "Bearer bearer-google-alice"}

    # 3. search_palomar via A2A message/send
    r_sp = client.post(
        "/a2a",
        headers=auth_headers,
        json={
            "jsonrpc": "2.0",
            "id": "2",
            "method": "message/send",
            "params": {
                "message": {
                    "parts": [{"type": "data", "data": {"action": "search_palomar", "query": "erdos 257"}}]
                }
            },
        },
    )
    assert r_sp.status_code == 200
    sp_res = r_sp.json()["result"]
    assert sp_res["status"]["state"] == "completed"
    assert sp_res["artifacts"][0]["parts"][1]["data"]["entries"][0]["id"] == "PALOMAR-2026-12-12-000071"
    task_id = sp_res["id"]

    # 4. tasks/get returns persisted task for owner
    r_get = client.post(
        "/a2a",
        headers=auth_headers,
        json={"jsonrpc": "2.0", "id": "3", "method": "tasks/get", "params": {"id": task_id}},
    )
    assert r_get.status_code == 200
    assert r_get.json()["result"]["id"] == task_id

    # 5. BYOK enforcement: prove_lean_campaign without BYOK key (non-dry-run) fails with -32602
    r_no_byok = client.post(
        "/a2a",
        headers=auth_headers,
        json={
            "jsonrpc": "2.0",
            "id": "4",
            "method": "message/send",
            "params": {
                "message": {
                    "parts": [
                        {
                            "type": "data",
                            "data": {
                                "action": "prove_lean_campaign",
                                "campaign_id": "a2a_demo",
                                "challenge_lean": "import Mathlib\ntheorem t_a2a : 1 = 1 := by sorry\n",
                                "backend_mode": "lean_loop",
                                "dry_run": False,
                            },
                        }
                    ]
                }
            },
        },
    )
    assert r_no_byok.status_code == 200
    assert r_no_byok.json()["error"]["code"] == -32602
    assert "BYOK" in r_no_byok.json()["error"]["message"]

    # 6. proof_pulse_status & steer_campaign via A2A + ephemeral BYOK header never persisted to SQLite
    r_steer = client.post(
        "/a2a",
        headers={**auth_headers, "X-Prover-Api-Key": "sk-ephemeral-a2a-never-saved"},
        json={
            "jsonrpc": "2.0",
            "id": "5",
            "method": "message/send",
            "params": {
                "message": {
                    "parts": [
                        {
                            "type": "data",
                            "data": {
                                "action": "steer_campaign",
                                "campaign_id": "a2a_demo",
                                "directive": "Focus directly on t_a2a via rfl.",
                            },
                        }
                    ]
                }
            },
        },
    )
    assert r_steer.status_code == 200
    assert r_steer.json()["result"]["status"]["state"] == "completed"
    assert b"sk-ephemeral-a2a-never-saved" not in db.db_path.read_bytes()

    r_status = client.post(
        "/a2a",
        headers=auth_headers,
        json={
            "jsonrpc": "2.0",
            "id": "6",
            "method": "message/send",
            "params": {
                "message": {
                    "parts": [{"type": "data", "data": {"action": "proof_pulse_status", "campaign_id": "a2a_demo"}}]
                }
            },
        },
    )
    assert r_status.status_code == 200
    assert r_status.json()["result"]["artifacts"][0]["parts"][1]["data"]["campaign_id"] == "a2a_demo"

    # 7. tasks/cancel marks task canceled
    r_cancel = client.post(
        "/a2a",
        headers=auth_headers,
        json={"jsonrpc": "2.0", "id": "7", "method": "tasks/cancel", "params": {"id": task_id}},
    )
    assert r_cancel.status_code == 200
    assert r_cancel.json()["result"]["status"]["state"] == "canceled"

    app.state.stop_all_managed()


