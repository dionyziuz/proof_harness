"""Unit tests for AlphaProof Nexus (arXiv:2605.22763v1) harness upgrades.

Covers:
1. Global Subgoal Proof Cache (`core_engine/subgoal_cache.py`)
2. Stall-Triggered Diversity Branching (`core_engine/diversity_brancher.py`)
3. EVOLVE-VALUE Co-Discovery (`core_engine/evolve_value.py`)
4. Automated Pre-Cycle-1 Challenge & Test Lemmas Gate (`scripts/preflight_challenge.py`)
"""

from __future__ import annotations

import importlib.util
import json
import subprocess
from pathlib import Path

import pytest

from core_engine.diversity_brancher import (
    run_stall_diversity_branching,
    score_sketch,
)
from core_engine.evolve_value import evolve_value, to_lean_rational
from core_engine.subgoal_cache import (
    autofill_sorry_subgoals,
    cache_stats,
    lookup_goal,
    record_verified_code,
)

_PREFLIGHT_PATH = Path(__file__).resolve().parent.parent / "scripts" / "preflight_challenge.py"
_spec = importlib.util.spec_from_file_location("preflight_challenge", _PREFLIGHT_PATH)
assert _spec is not None and _spec.loader is not None
_preflight_mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_preflight_mod)
run_preflight = _preflight_mod.run_preflight


# ---------------------------------------------------------------------------
# 1. Global Subgoal Proof Cache (#3)
# ---------------------------------------------------------------------------

def test_subgoal_cache_record_lookup_and_autofill(tmp_path: Path) -> None:
    db = tmp_path / "subgoal.sqlite"
    verified_src = """
lemma helper_add_comm_nat (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

lemma incomplete_helper (n : Nat) : n = n := by
  sorry
"""
    inserted = record_verified_code(verified_src, task_id="test_task", db_path=db)
    assert inserted == 1

    # Whitespace/comment normalization should still hit the cached proof.
    hit = lookup_goal("(a b : Nat)   :   a + b = b + a -- trailing comment", db_path=db)
    assert hit is not None
    assert hit["decl_name"] == "helper_add_comm_nat"
    assert "Nat.add_comm" in hit["proof_body"]
    assert hit["hits"] == 1

    # Sorry-stub autofill replaces matching stub in 0 LLM tokens.
    candidate = """
lemma renamed_comm (a b : Nat) : a + b = b + a := by sorry
lemma other_goal (n : Nat) : n + 1 > n := by sorry
"""
    filled, notes = autofill_sorry_subgoals(candidate, db_path=db)
    assert len(notes) == 1
    assert "renamed_comm <- helper_add_comm_nat" in notes[0]
    assert "exact Nat.add_comm a b" in filled
    assert "lemma other_goal (n : Nat) : n + 1 > n := by sorry" in filled

    stats = cache_stats(db_path=db)
    assert stats["entries"] == 1
    assert stats["hits"] >= 2


# ---------------------------------------------------------------------------
# 2. Stall-Triggered Diversity Branching (#4)
# ---------------------------------------------------------------------------

def test_diversity_brancher_gating_and_llm_selection(monkeypatch: pytest.MonkeyPatch) -> None:
    # Not triggered below threshold
    monkeypatch.setenv("ENABLE_DIVERSITY_BRANCHING", "1")
    res_low = run_stall_diversity_branching(
        consecutive_zero_decls=2,
        problem_summary="Prove bound on prime gaps",
    )
    assert not res_low.triggered
    assert res_low.brief_injection == ""

    # Disabled via env var
    monkeypatch.setenv("ENABLE_DIVERSITY_BRANCHING", "0")
    res_off = run_stall_diversity_branching(
        consecutive_zero_decls=4,
        problem_summary="Prove bound on prime gaps",
    )
    assert not res_off.triggered

    # Triggered with mocked LLM returning 3 orthogonal branches
    monkeypatch.setenv("ENABLE_DIVERSITY_BRANCHING", "1")
    mock_payload = json.dumps(
        {
            "branches": [
                {
                    "title": "Repeat Direct Pointwise Bound",
                    "paradigm": "Direct",
                    "sketch": "Handwave pointwise prime gap bound using sorry.",
                },
                {
                    "title": "Fourier Bulk-vs-Exceptional Splitting",
                    "paradigm": "Averaging / Bulk-vs-Exceptional Relaxation",
                    "sketch": (
                        "1. Split frequencies into exceptional set and cancelling bulk with explicit rational slack.\n"
                        "2. Apply second-moment Cauchy-Schwarz averaging over Finset sums.\n"
                        "3. Verify constants with evolve_value in Python and bridge to target via 0-sorry conditional lemma."
                    ),
                },
                {
                    "title": "CRT Witness Construction",
                    "paradigm": "Top-Down Conditional Bridge & Witness Engineering",
                    "sketch": (
                        "1. Construct explicit CRT block witness with symmetry.\n"
                        "2. Check satisfiability in Python."
                    ),
                },
            ]
        }
    )

    res = run_stall_diversity_branching(
        consecutive_zero_decls=3,
        problem_summary="Prove prime gap density estimate",
        validation_summary="Pointwise bound stalled for 3 cycles",
        blocked_routes=["direct pointwise prime gap bound"],
        llm_caller=lambda _sys, _usr: mock_payload,
    )
    assert res.triggered
    assert not res.used_fallback
    assert len(res.sketches) == 3
    assert res.winner is not None
    assert res.winner.title == "Fourier Bulk-vs-Exceptional Splitting"
    assert "STALL-TRIGGERED DIVERSITY BRANCHING" in res.brief_injection
    assert res.winner.title in res.brief_injection


def test_diversity_brancher_graceful_fallback() -> None:
    def _unreachable(_sys: str, _usr: str) -> None:
        raise ConnectionError("Connection refused to http://192.168.4.25:8000/v1")

    res = run_stall_diversity_branching(
        consecutive_zero_decls=3,
        problem_summary="Erdos conjecture on Sidon extensions",
        validation_summary="0 new decls for 3 cycles",
        recent_lemmas=["c1_base_bound", "c2_finset_card"],
        llm_caller=_unreachable,
        force_enable=True,
    )
    assert res.triggered
    assert res.used_fallback
    assert len(res.sketches) == 3
    assert res.winner is not None
    assert "deterministic fallback" in res.brief_injection


def test_score_sketch_penalizes_blocked_routes() -> None:
    nov_blocked, _, _, _ = score_sketch(
        sketch_text="Apply direct pointwise Cauchy bound on residue classes",
        blocked_routes=["direct pointwise Cauchy bound on residue classes"],
    )
    nov_fresh, _, _, _ = score_sketch(
        sketch_text="Use Mellin transform spectral decomposition with exceptional set splitting",
        blocked_routes=["direct pointwise Cauchy bound on residue classes"],
    )
    assert nov_fresh > nov_blocked


# ---------------------------------------------------------------------------
# 3. EVOLVE-VALUE Co-Discovery (#2)
# ---------------------------------------------------------------------------

def test_evolve_value_1d_and_rational_snapping() -> None:
    # Minimize c >= 0 such that c^2 >= 2 (optimal ~ 1.41421356, clean rational e.g. 17/12 or 99/70)
    res = evolve_value(
        objective=lambda c: c,
        bounds=(0.0, 5.0),
        predicate=lambda c: c * c >= 2.0,
        direction="minimize",
        max_evals=200,
        max_denominator=100,
        lean_type="ℝ",
    )
    assert res.success
    assert res.best_value is not None
    assert res.best_value * res.best_value >= 2.0
    assert res.best_value < 1.45
    assert "ℝ" in res.lean_literal

    # Integer maximization
    res_int = evolve_value(
        objective=lambda n: n,
        bounds=(1, 50),
        predicate=lambda n: n * n <= 200,
        direction="maximize",
        integer=True,
        lean_type="ℕ",
    )
    assert res_int.success
    assert res_int.best_value == 14
    assert res_int.lean_literal == "(14 : ℕ)"


def test_evolve_value_multi_param_and_fail_closed() -> None:
    res = evolve_value(
        objective=lambda p: p["alpha"] ** 2 + p["beta"] ** 2,
        bounds={"alpha": (0.0, 2.0), "beta": (0.0, 2.0)},
        predicate=lambda p: p["alpha"] + p["beta"] >= 1.5,
        direction="minimize",
        max_evals=250,
        max_denominator=50,
    )
    assert res.success
    assert isinstance(res.best_value, dict)
    assert res.best_value["alpha"] + res.best_value["beta"] >= 1.5 - 1e-9
    assert res.best_score < 1.25  # optimal is 0.75^2 + 0.75^2 = 1.125
    assert "alpha :=" in res.lean_literal and "beta :=" in res.lean_literal

    # Fail-closed when predicate is unsatisfiable or raises
    res_fail = evolve_value(
        objective=lambda x: 1.0 / (x - x),
        bounds=(0.0, 1.0),
        max_evals=30,
    )
    assert not res_fail.success
    assert res_fail.feasible_count == 0

    frac, lit = to_lean_rational(0.75, max_denominator=10, lean_type="ℚ")
    assert str(frac) == "3/4"
    assert lit == "((3 : ℚ) / 4)"


# ---------------------------------------------------------------------------
# 4. Automated Pre-Cycle-1 Challenge & Test Lemmas Preflight Gate (#5)
# ---------------------------------------------------------------------------

def _make_custom_campaign(work_dir: Path, include_custom_json: bool = True) -> Path:
    bundle = work_dir / "task_bundle"
    bundle.mkdir(parents=True, exist_ok=True)
    if include_custom_json:
        (bundle / "custom_bundle.json").write_text(json.dumps({"custom": True}), encoding="utf-8")
    (bundle / "manifest.json").write_text(
        json.dumps({"task_id": "demo_task", "theorem_names": ["Bounty.target"]}),
        encoding="utf-8",
    )
    (bundle / "Challenge.lean").write_text(
        "import Mathlib\nnamespace Bounty\ntheorem target : True := by trivial\nend Bounty\n",
        encoding="utf-8",
    )
    return bundle


def test_preflight_requires_custom_bundle_json(tmp_path: Path) -> None:
    _make_custom_campaign(tmp_path, include_custom_json=False)
    res = run_preflight(work_dir=tmp_path, skip_lean=True)
    assert not res["ok"]
    assert any("custom_bundle.json" in e for e in res["errors"])


def test_preflight_challenge_and_test_lemmas_gate(tmp_path: Path) -> None:
    _make_custom_campaign(tmp_path, include_custom_json=True)
    (tmp_path / "TestLemmas.lean").write_text(
        "lemma sanity_check : (1 : Nat) + 1 = 2 := by rfl\n",
        encoding="utf-8",
    )

    def _ok_runner(cmd, **_kwargs):
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    res_ok = run_preflight(work_dir=tmp_path, validator_root=tmp_path, runner=_ok_runner)
    assert res_ok["ok"]
    assert any(c["name"] == "test_lemmas" and c["ok"] for c in res_ok["checks"])

    # Reject TestLemmas.lean containing sorry
    (tmp_path / "TestLemmas.lean").write_text(
        "lemma bad_sanity : False := by sorry\n",
        encoding="utf-8",
    )
    res_sorry = run_preflight(work_dir=tmp_path, validator_root=tmp_path, runner=_ok_runner)
    assert not res_sorry["ok"]
    assert any("sorry" in e for e in res_sorry["errors"])

    # Reject when Challenge.lean fails compilation
    (tmp_path / "TestLemmas.lean").unlink()

    def _fail_runner(cmd, **_kwargs):
        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="unknown identifier 'bad'")

    res_fail = run_preflight(work_dir=tmp_path, validator_root=tmp_path, runner=_fail_runner)
    assert not res_fail["ok"]
    assert any("Challenge.lean failed to compile" in e for e in res_fail["errors"])
