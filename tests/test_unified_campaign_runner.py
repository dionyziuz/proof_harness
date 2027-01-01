"""Unit tests for the unified `core_engine` campaign runner, steering auditor,
library aggregator, pure-provider ladders, WIRING mode, milestones, external
workspace attachment, and `scripts/launch_tier.sh --dry-run`.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

from fastapi.testclient import TestClient
import pytest

from core_engine import campaign_runner, library_aggregator, steering_auditor
from core_engine.campaign_runner import (
    CampaignManager,
    build_synthesis_ladder,
    detect_cycle_mode,
    find_resume_cycle,
    resolve_cycle_budget,
    write_cycle_state,
)
from core_engine.library_aggregator import compute_milestone_progress
from core_engine.steering_auditor import (
    SYSTEM_PROMPT,
    get_auditor_fallback_model,
    parse_and_apply_milestone_aliases,
    parse_and_apply_pitch_updates,
    parse_prune_declarations,
    parse_steering_update,
    resolve_provider_family,
)
from web_api.auth import AuthManager
from web_api.byok import UserKeyStore
from web_api.db import ProofHarnessDB
from web_api.server import create_app

PROJECT_ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# 1. core_engine.steering_auditor: imports, Rules 14-15, and tag parsing
# ---------------------------------------------------------------------------


def test_steering_auditor_system_prompt_preserves_rules_14_and_15() -> None:
    assert "Degeneracy, Empty-Support & Paper-Parameter Fidelity Gate" in SYSTEM_PROMPT
    assert "DEAD_SEAM" in SYSTEM_PROMPT
    assert "HOLLOW_WRAPPER" in SYSTEM_PROMPT
    assert "<STEERING_GUIDANCE_UPDATE>" in SYSTEM_PROMPT
    assert "<MILESTONE_ALIASES_UPDATE>" in SYSTEM_PROMPT
    assert "<EXPEDITION_PITCH_UPDATE>" in SYSTEM_PROMPT


def test_steering_auditor_tag_parsing_and_applications(tmp_path: Path) -> None:
    work_dir = tmp_path / "demo_ws"
    work_dir.mkdir(parents=True)
    (work_dir / "Verified_Library.lean").write_text(
        "import Mathlib\n\n"
        "theorem c12_core_bridge : True := by trivial\n"
        "lemma c13_sub_pitch_lemma : 1 = 1 := by rfl\n",
        encoding="utf-8",
    )
    milestones = [
        {
            "name": "Core Bridge",
            "weight": 20,
            "aliases": ["old_bridge_name"],
            "pitches": [
                {
                    "id": "p_dead",
                    "name": "Dead shortcut",
                    "weight": 5,
                    "status": "active",
                    "aliases": ["c9_dead_shortcut"],
                }
            ],
        },
        {
            "name": "Final Target",
            "weight": 80,
            "aliases": ["theorem target"],
        },
    ]
    ms_path = work_dir / "milestones.json"
    ms_path.write_text(json.dumps(milestones, indent=2), encoding="utf-8")

    response = """
## AUDIT REPORT
- **Executive Verdict:** Closing Wiring

<STEERING_GUIDANCE_UPDATE>
```markdown
# Updated Steering Guidance
## Section 4
CYCLE_MODE: WIRING
Focus exclusively on closing the remaining bridge.
```
</STEERING_GUIDANCE_UPDATE>

<MILESTONE_ALIASES_UPDATE>
{"0": ["c12_core_bridge", "unverified_fake_lemma"], "1": ["c12_core_bridge"]}
</MILESTONE_ALIASES_UPDATE>

<EXPEDITION_PITCH_UPDATE>
{
  "abandon": ["0.p_dead"],
  "add": [
    {
      "milestone_idx": 0,
      "id": "p_new_ridge",
      "name": "Fresh orthogonal ridge",
      "weight": 6,
      "aliases": ["c13_sub_pitch_lemma"]
    }
  ]
}
</EXPEDITION_PITCH_UPDATE>

<PRUNE_DECLARATIONS>["c4_vacuous_dead_lemma", "c5_stale_helper"]</PRUNE_DECLARATIONS>
"""
    parsed_steering = parse_steering_update(response)
    assert parsed_steering is not None
    assert parsed_steering.startswith("# Updated Steering Guidance")
    assert "CYCLE_MODE: WIRING" in parsed_steering
    assert "```" not in parsed_steering

    assert parse_steering_update("<NO_STEERING_UPDATE_NEEDED/>") is None

    pruned = parse_prune_declarations(response)
    assert pruned == ["c4_vacuous_dead_lemma", "c5_stale_helper"]
    assert parse_prune_declarations('<RETIRED_DECLS_PRUNE>["c1_old"]</RETIRED_DECLS_PRUNE>') == ["c1_old"]

    added_aliases = parse_and_apply_milestone_aliases(work_dir, response, dry_run=False)
    # Only verified alias on non-target milestone 0 is accepted; unverified & target milestone 1 rejected
    assert added_aliases == {"0": ["c12_core_bridge"]}

    pitch_res = parse_and_apply_pitch_updates(work_dir, response, dry_run=False)
    assert pitch_res == {"abandoned": ["0.p_dead"], "added": ["0.p_new_ridge"]}

    updated_ms = json.loads(ms_path.read_text(encoding="utf-8"))
    assert "c12_core_bridge" in updated_ms[0]["aliases"]
    assert "c12_core_bridge" not in updated_ms[1]["aliases"]
    p_map = {p["id"]: p for p in updated_ms[0]["pitches"]}
    assert p_map["p_dead"]["status"] == "abandoned"
    assert p_map["p_new_ridge"]["status"] == "active"
    assert p_map["p_new_ridge"]["weight"] == 6


# ---------------------------------------------------------------------------
# 2. Pure-Provider Synthesis & Auditor Ladders (Zero Cross-Provider Leakage)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("fast_sync", [False, True])
def test_pure_provider_claude_ladder_never_falls_back_to_gemini(fast_sync: bool) -> None:
    for claude_model in ("claude-opus-5-5-medium", "claude-opus-5-5-high", "claude-sonnet-5-5-high"):
        ladder = build_synthesis_ladder(claude_model, fast_final_sync=fast_sync)
        assert ladder, f"Expected non-empty ladder for {claude_model}"
        for m, timeout_s in ladder:
            assert m.startswith("claude-"), f"Cross-provider leak! {claude_model} fell back to {m}"
            assert "gemini" not in m.lower()
            assert timeout_s > 0
        fb = get_auditor_fallback_model(claude_model)
        assert fb is not None and fb.startswith("claude-")
        assert "gemini" not in fb.lower()


def test_pure_provider_isolation_across_all_families() -> None:
    assert resolve_provider_family("claude-opus-5-5-medium") == "claude"
    assert resolve_provider_family("gemini-4-neon-high") == "gemini"
    assert resolve_provider_family("muse-ember-1.1") == "muse"
    assert resolve_provider_family("qwen-4-35b") == "qwen"

    gemini_ladder = build_synthesis_ladder("gemini-4-neon-high", fast_final_sync=False)
    assert all(m.startswith("gemini-") for m, _ in gemini_ladder)
    assert all("claude" not in m for m, _ in gemini_ladder)

    muse_ladder = build_synthesis_ladder("muse-ember-1.1", fast_final_sync=False)
    assert muse_ladder == [("muse-ember-1.1", 600)]
    assert get_auditor_fallback_model("muse-ember-1.1") is None

    qwen_ladder = build_synthesis_ladder("qwen-4-35b", fast_final_sync=False)
    assert qwen_ladder == [("qwen-4-35b", 600)]
    assert get_auditor_fallback_model("qwen-4-35b") is None


# ---------------------------------------------------------------------------
# 3. WIRING Mode Detection, Smart Resume & milestones.json Progress
# ---------------------------------------------------------------------------


def test_wiring_mode_detection_and_budget(tmp_path: Path) -> None:
    work_dir = tmp_path / "wiring_ws"
    work_dir.mkdir()

    # Default -> standard
    mode, _ = detect_cycle_mode(work_dir, cycle=10)
    assert mode == "standard"
    assert resolve_cycle_budget(mode, 6, 4) == (6, 4)

    # STEERING_GUIDANCE.md explicit CYCLE_MODE: WIRING -> wiring + elevated budget
    (work_dir / "STEERING_GUIDANCE.md").write_text(
        "# Steering\n## Section 4\nCYCLE_MODE: WIRING\nGlue existing lemmas.\n",
        encoding="utf-8",
    )
    mode, src = detect_cycle_mode(work_dir, cycle=10)
    assert mode == "wiring"
    assert src == "STEERING_GUIDANCE.md"
    assert resolve_cycle_budget(mode, 6, 4) == (10, 6)

    # TACTICAL_STEERING.md takes highest precedence
    (work_dir / "TACTICAL_STEERING.md").write_text("CYCLE_MODE: STANDARD\n", encoding="utf-8")
    mode2, src2 = detect_cycle_mode(work_dir, cycle=10)
    assert mode2 == "standard"
    assert src2 == "TACTICAL_STEERING.md"


def test_smart_resume_skips_completed_cycles(tmp_path: Path) -> None:
    work_dir = tmp_path / "resume_ws"
    work_dir.mkdir()
    write_cycle_state(work_dir, 1, "done", passed=False)
    write_cycle_state(work_dir, 2, "done", passed=False)
    write_cycle_state(work_dir, 3, "aggregation", passed=False, val_summary="ok")

    cyc, state = find_resume_cycle(work_dir, "demo_task")
    assert cyc == 3
    assert state["phase"] == "aggregation"


def test_milestones_json_progress_calculation(tmp_path: Path) -> None:
    work_dir = tmp_path / "ms_ws"
    work_dir.mkdir()
    (work_dir / "Verified_Library.lean").write_text(
        "import Mathlib\n\n"
        "theorem c1_stage_a_done : True := by trivial\n"
        "lemma c2_pitch_active_hit : True := by trivial\n"
        "lemma c2_pitch_abandoned_hit : True := by trivial\n",
        encoding="utf-8",
    )
    ms_spec = [
        {"name": "Stage A", "weight": 40, "aliases": ["c1_stage_a_done"]},
        {
            "name": "Stage B",
            "weight": 40,
            "aliases": ["c99_stage_b_master"],
            "pitches": [
                {"id": "p1", "name": "Active pitch", "weight": 15, "status": "active", "aliases": ["c2_pitch_active_hit"]},
                {"id": "p2", "name": "Abandoned pitch", "weight": 20, "status": "abandoned", "aliases": ["c2_pitch_abandoned_hit"]},
            ],
        },
        {"name": "Target", "weight": 20, "aliases": ["theorem target "]},
    ]
    (work_dir / "milestones.json").write_text(json.dumps(ms_spec, indent=2), encoding="utf-8")

    prog = compute_milestone_progress(work_dir)
    assert prog["has_milestones"] is True
    assert prog["completed"] == 1
    assert prog["total"] == 3
    # 40 (Stage A) + 15 (active pitch p1; abandoned p2 earns 0) = 55 / 100 = 55.0%
    assert prog["earned_weight"] == 55.0
    assert prog["total_weight"] == 100.0
    assert prog["progress_pct"] == 55.0


# ---------------------------------------------------------------------------
# 4. CampaignManager External Workspace Attachment & Web API Endpoints
# ---------------------------------------------------------------------------


def test_campaign_manager_attach_external_workspace_and_milestones(tmp_path: Path) -> None:
    managed_root = tmp_path / "managed_campaigns"
    ext_ws = tmp_path / "external_research_campaign"
    ext_ws.mkdir(parents=True)
    (ext_ws / "Challenge.lean").write_text("import Mathlib\ntheorem target : 1 + 1 = 2 := by sorry\n", encoding="utf-8")
    (ext_ws / "STEERING_GUIDANCE.md").write_text("# External Steering\nCYCLE_MODE: WIRING\n", encoding="utf-8")
    (ext_ws / "Verified_Library.lean").write_text(
        "import Mathlib\n\nlemma c5_helper_one : 2 = 2 := by rfl\n", encoding="utf-8"
    )
    (ext_ws / "milestones.json").write_text(
        json.dumps(
            [
                {"name": "Helper 1", "weight": 50, "aliases": ["c5_helper_one"]},
                {"name": "Target", "weight": 50, "aliases": ["theorem target "]},
            ]
        ),
        encoding="utf-8",
    )

    mgr = CampaignManager(campaigns_root=managed_root)
    attached = mgr.attach_workspace(ext_ws, campaign_id="ext_demo", name="External Demo")
    assert attached["campaign_id"] == "ext_demo"
    assert attached["attached"] is True
    assert Path(attached["work_dir"]).resolve() == ext_ws.resolve()
    assert attached["cycle_mode"] == "wiring"
    assert attached["milestones"]["has_milestones"] is True
    assert attached["milestones"]["progress_pct"] == 50.0
    # Non-destructive: did NOT copy files into managed_root/ext_demo or create campaign.json in ext_ws
    assert not (managed_root / "ext_demo").exists()
    assert not (ext_ws / "campaign.json").exists()

    # Persists across manager restarts and appears in list_campaigns()
    mgr2 = CampaignManager(campaigns_root=managed_root)
    listed = mgr2.list_campaigns()
    assert any(c["campaign_id"] == "ext_demo" and c["milestones"]["progress_pct"] == 50.0 for c in listed)

    # Steering read works directly on attached workspace
    assert "CYCLE_MODE: WIRING" in mgr2.read_steering("ext_demo")

    # Detach removes registry entry without deleting external files
    det = mgr2.detach_workspace("ext_demo")
    assert det["detached"] is True
    assert (ext_ws / "Verified_Library.lean").is_file()
    assert not any(c["campaign_id"] == "ext_demo" for c in mgr2.list_campaigns())


def test_web_api_attach_endpoint_and_milestones(tmp_path: Path) -> None:
    ext_ws = tmp_path / "api_ext_ws"
    ext_ws.mkdir()
    (ext_ws / "Challenge.lean").write_text("import Mathlib\ntheorem target : True := by sorry\n", encoding="utf-8")
    (ext_ws / "Verified_Library.lean").write_text("import Mathlib\nlemma c1_ok : True := by trivial\n", encoding="utf-8")
    (ext_ws / "milestones.json").write_text(
        json.dumps([{"name": "Step 1", "weight": 25, "aliases": ["c1_ok"]}, {"name": "Target", "weight": 75, "aliases": ["theorem target "]}]),
        encoding="utf-8",
    )

    mgr = CampaignManager(campaigns_root=tmp_path / "web_camps")
    db = ProofHarnessDB(db_path=tmp_path / "web.db")
    auth = AuthManager(disable_auth=True, session_secret="test-secret")
    key_store = UserKeyStore(db=db, key_secret="test-key-secret")
    app = create_app(manager=mgr, auth_manager=auth, key_store=key_store, db=db)
    client = TestClient(app)

    r = client.post("/api/campaigns/attach", json={"work_dir": str(ext_ws), "campaign_id": "sp_ext", "name": "SP Ext"})
    assert r.status_code == 201, r.text
    body = r.json()
    assert body["campaign_id"] == "sp_ext"
    assert body["attached"] is True
    assert body["milestones"]["progress_pct"] == 25.0

    r_get = client.get("/api/campaigns/sp_ext")
    assert r_get.status_code == 200
    assert r_get.json()["milestones"]["progress_pct"] == 25.0

    r_det = client.delete("/api/campaigns/sp_ext/detach")
    assert r_det.status_code == 200
    assert r_det.json()["detached"] is True


# ---------------------------------------------------------------------------
# 5. Zero Personal/Secret Leakage in core_engine/ & scripts/launch_tier.sh --dry-run
# ---------------------------------------------------------------------------


def test_core_engine_has_no_hardcoded_personal_paths() -> None:
    for mod_path in (
        PROJECT_ROOT / "core_engine" / "steering_auditor.py",
        PROJECT_ROOT / "core_engine" / "library_aggregator.py",
        PROJECT_ROOT / "core_engine" / "campaign_runner.py",
    ):
        txt = mod_path.read_text(encoding="utf-8")
        assert "data/personal" not in txt, f"Personal path leaked into {mod_path.name}"
        assert "data/web_workspaces" not in txt, f"web_workspaces path leaked into {mod_path.name}"
        assert ".env.neon" not in txt and ".env.claude" not in txt, f"Personal .env leaked into {mod_path.name}"


def test_launch_tier_dry_run_sp_v2_and_stage9() -> None:
    script = PROJECT_ROOT / "scripts" / "launch_tier.sh"
    assert script.is_file()

    # Check SP v2 (high tier) if workspace exists locally
    sp_dir = PROJECT_ROOT / "data" / "personal" / "numbertheory" / "oai_smooth_shifted_primes"
    sp_task = sp_dir / "task_oai_smooth_shifted_primes.json"
    if sp_dir.is_dir() and sp_task.is_file():
        proc = subprocess.run(
            ["bash", str(script), "--dry-run", "high", "test_sp_dryrun", str(sp_dir), str(sp_task), "5", "16.0"],
            cwd=str(PROJECT_ROOT),
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert proc.returncode == 0, f"SP v2 dry-run failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        assert "[DRY-RUN] tier=high" in proc.stdout
        assert "-m core_engine.campaign_runner" in proc.stdout
        assert "SYNTH_PRIMARY_MODEL=gemini-4-neon-high" in proc.stdout
        assert "TRANCHE_AUDIT_MODEL=gemini-4-neon-xhigh" in proc.stdout
        assert "--prover-model gemini-4-neon-high" in proc.stdout

    # Check Stage IX (claude_medium tier) if workspace exists locally
    s9_dir = PROJECT_ROOT / "data" / "personal" / "physics" / "qte_stage9_emergent_spectral_dim"
    s9_task = s9_dir / "task_qte_stage9_emergent_spectral_dim.json"
    if s9_dir.is_dir() and s9_task.is_file():
        proc2 = subprocess.run(
            ["bash", str(script), "claude_medium", "test_s9_dryrun", str(s9_dir), str(s9_task), "5", "16.0", "--dry-run"],
            cwd=str(PROJECT_ROOT),
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
        assert proc2.returncode == 0, f"Stage IX dry-run failed:\nSTDOUT:\n{proc2.stdout}\nSTDERR:\n{proc2.stderr}"
        assert "[DRY-RUN] tier=claude_medium" in proc2.stdout
        assert "-m core_engine.campaign_runner" in proc2.stdout
        assert "SYNTH_PRIMARY_MODEL=claude-opus-5-5-medium" in proc2.stdout
        assert "TRANCHE_AUDIT_MODEL=claude-opus-5-5-high" in proc2.stdout
        assert "--prover-model claude-sonnet-5-5-high" in proc2.stdout


def test_unified_cli_help_and_backward_compat_wrappers() -> None:
    proc = subprocess.run(
        [sys.executable, "-m", "core_engine.campaign_runner", "--help"],
        cwd=str(PROJECT_ROOT),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert proc.returncode == 0
    for flag in ("--work-dir", "--task-file", "--dry-run", "--cycles", "--prover-model", "--restart-cycle"):
        assert flag in proc.stdout

    # Backward-compatible wrapper scripts (when present locally) parse --help cleanly
    for rel in (
        "data/personal/numbertheory/carbon_deep_steering_audit.py",
        "data/personal/numbertheory/aggregate_verified_lemmas.py",
        "data/personal/numbertheory/run_autonomous_loop.py",
    ):
        p = PROJECT_ROOT / rel
        if p.is_file():
            wproc = subprocess.run(
                [sys.executable, str(p), "--help"],
                cwd=str(PROJECT_ROOT),
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            assert wproc.returncode == 0, f"Wrapper {rel} --help failed: {wproc.stderr}"
