"""Unit tests for Automatic Periodic Tree-Shaking (`core_engine/tree_shaker.py`)."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from core_engine.tree_shaker import (
    load_treeshake_state,
    maybe_auto_treeshake,
    parse_lean_blocks,
    should_trigger_treeshake,
    split_header_and_body,
    tree_shake_library,
)


def _padding_lines(n: int, prefix: str = "  have _h := rfl") -> str:
    return "\n".join(f"{prefix} -- pad {i}" for i in range(n))


def test_verbatim_shared_pack_and_directives_preserved(tmp_path: Path) -> None:
    lib_text = """import Mathlib

-- === BEGIN SHARED PACK: pack_core.lean ===
namespace SharedPack
lemma pack_internal_helper (n : Nat) : n = n := rfl
end SharedPack
-- === END SHARED PACK: pack_core.lean ===

open Nat
set_option maxHeartbeats 400000

namespace Arena
variable (k : Nat)
scoped notation "MY_ZERO" => helper_for_notation

def helper_for_notation : Nat := 0

lemma c1_dead_lemma (x : Nat) : x = x := by
  rfl

lemma active_dep (x : Nat) : x + 0 = x := by
  exact Nat.add_zero x

lemma target_main (x : Nat) : x + 0 = x := by
  exact active_dep x

end Arena
"""
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(lib_text, encoding="utf-8")

    res = tree_shake_library(
        tmp_path,
        cycle=12,
        min_pruned_lines=1,
        verify_lean=False,
    )
    assert res.replaced
    assert res.pruned_decls == 1
    assert "Arena.c1_dead_lemma" in res.pruned_names

    new_text = lib_path.read_text(encoding="utf-8")
    # Shared pack preserved verbatim
    assert "-- === BEGIN SHARED PACK: pack_core.lean ===" in new_text
    assert "lemma pack_internal_helper" in new_text
    assert "-- === END SHARED PACK: pack_core.lean ===" in new_text
    # Scope and notation directives preserved
    assert "open Nat" in new_text
    assert "set_option maxHeartbeats 400000" in new_text
    assert "namespace Arena" in new_text
    assert "variable (k : Nat)" in new_text
    assert 'scoped notation "MY_ZERO" => helper_for_notation' in new_text
    assert "end Arena" in new_text
    # Notation dependency and target + transitive dep kept
    assert "def helper_for_notation" in new_text
    assert "lemma active_dep" in new_text
    assert "lemma target_main" in new_text
    # Dead lemma pruned
    assert "c1_dead_lemma" not in new_text


def test_smart_bfs_root_discovery_sources(tmp_path: Path) -> None:
    # Build library exercising all 4 root discovery channels:
    # 1. STEERING_GUIDANCE.md -> `steered_anchor` -> transitive `steered_dep`
    # 2. Challenge.lean -> `challenge_goal`
    # 3. recent_cycles=3 -> c8_, c9_, c10_ kept; c2_ dead pruned
    # 4. protected_prefixes (`sp2_g3_`) and extra_roots (`manual_keep`)
    lib_text = """import Mathlib

lemma steered_dep : True := trivial

lemma steered_anchor : True := by
  exact steered_dep

lemma challenge_goal : True := trivial

lemma sp2_g3_frontier : True := trivial

lemma manual_keep : True := trivial

lemma c2_old_dead : True := by
  trivial

lemma c8_recent_a : True := trivial
lemma c9_recent_b : True := trivial
lemma c10_recent_c : True := trivial
"""
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(lib_text, encoding="utf-8")

    (tmp_path / "STEERING_GUIDANCE.md").write_text(
        "Next cycle should build directly on `steered_anchor`.\n",
        encoding="utf-8",
    )
    (tmp_path / "Challenge.lean").write_text(
        "import Mathlib\ntheorem challenge_goal : True := by sorry\n",
        encoding="utf-8",
    )

    res = tree_shake_library(
        tmp_path,
        cycle=10,
        recent_cycles=3,
        extra_roots=["manual_keep"],
        min_pruned_lines=1,
        verify_lean=False,
    )
    assert res.replaced
    assert res.pruned_names == ["c2_old_dead"]

    kept = lib_path.read_text(encoding="utf-8")
    for expected in (
        "steered_dep",
        "steered_anchor",
        "challenge_goal",
        "sp2_g3_frontier",
        "manual_keep",
        "c8_recent_a",
        "c9_recent_b",
        "c10_recent_c",
    ):
        assert expected in kept
    assert "c2_old_dead" not in kept


def test_atomic_verification_gate_and_artifacts(tmp_path: Path) -> None:
    dead_body = _padding_lines(20)
    lib_text = (
        "import Mathlib\n\n"
        f"lemma c1_huge_dead : True := by\n{dead_body}\n  trivial\n\n"
        "lemma target_ok : True := by\n  trivial\n"
    )
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(lib_text, encoding="utf-8")

    # 1. Failing Lean verifier must leave Verified_Library.lean completely untouched.
    def _fail_runner(cmd, **_kwargs):
        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="error: unknown identifier")

    res_fail = tree_shake_library(
        tmp_path,
        cycle=7,
        min_pruned_lines=10,
        verify_lean=True,
        validator_root=tmp_path,
        lean_runner=_fail_runner,
    )
    assert not res_fail.replaced
    assert res_fail.lean_verified is False
    assert "Lean verification failed" in res_fail.reason
    assert lib_path.read_text(encoding="utf-8") == lib_text
    # No stray temp files left in work_dir
    assert not list(tmp_path.glob("*.tmp.lean"))

    # 2. Passing Lean verifier atomically replaces Verified_Library.lean and saves backup + parked decls.
    def _ok_runner(cmd, **_kwargs):
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    res_ok = tree_shake_library(
        tmp_path,
        cycle=7,
        min_pruned_lines=10,
        verify_lean=True,
        validator_root=tmp_path,
        lean_runner=_ok_runner,
    )
    assert res_ok.replaced
    assert res_ok.lean_verified is True
    assert res_ok.pruned_lines >= 10
    assert res_ok.backup_path == (
        tmp_path / "archive" / "library_backups" / "pre_treeshake_c7" / "Verified_Library.lean"
    )
    assert res_ok.backup_path.is_file()
    assert res_ok.backup_path.read_text(encoding="utf-8") == lib_text

    assert res_ok.parked_path == (
        tmp_path / "archive" / "parked_unused_lemmas" / "parked_c7_treeshake.lean"
    )
    assert res_ok.parked_path.is_file()
    assert "c1_huge_dead" in res_ok.parked_path.read_text(encoding="utf-8")
    assert "c1_huge_dead" not in lib_path.read_text(encoding="utf-8")
    assert "target_ok" in lib_path.read_text(encoding="utf-8")


def test_min_pruned_lines_skips_lean_verification(tmp_path: Path) -> None:
    lib_text = (
        "import Mathlib\n\n"
        "lemma c1_tiny_dead : True := trivial\n"
        "lemma target_ok : True := trivial\n"
    )
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(lib_text, encoding="utf-8")

    called = {"count": 0}

    def _spy_runner(cmd, **_kwargs):
        called["count"] += 1
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    res = tree_shake_library(
        tmp_path,
        cycle=5,
        min_pruned_lines=500,
        verify_lean=True,
        validator_root=tmp_path,
        lean_runner=_spy_runner,
    )
    assert not res.replaced
    assert called["count"] == 0
    assert "min_pruned_lines" in res.reason
    assert lib_path.read_text(encoding="utf-8") == lib_text


def test_failsafe_when_no_roots_discovered(tmp_path: Path) -> None:
    lib_text = "import Mathlib\n\nlemma orphan_a : True := trivial\nlemma orphan_b : True := trivial\n"
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(lib_text, encoding="utf-8")

    res = tree_shake_library(
        tmp_path,
        cycle=5,
        min_pruned_lines=1,
        verify_lean=False,
    )
    assert not res.replaced
    assert res.root_count == 0
    assert "fail-safe" in res.reason.lower()
    assert lib_path.read_text(encoding="utf-8") == lib_text


def test_trigger_policy_and_state_persistence(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Below 15,000 lines never triggers
    ok, _ = should_trigger_treeshake(14999, cycle=30, state={"last_treeshake_lines": 0, "last_treeshake_cycle": 0})
    assert not ok

    # Growth >= 10,000 lines with >= 15,000 total triggers
    ok, _ = should_trigger_treeshake(15000, cycle=5, state={"last_treeshake_lines": 0, "last_treeshake_cycle": 0})
    assert ok

    # Growth < 10,000 and cycle delta < 25 does not trigger
    ok, _ = should_trigger_treeshake(22000, cycle=20, state={"last_treeshake_lines": 15000, "last_treeshake_cycle": 5})
    assert not ok

    # Cycle delta >= 25 with >= 20,000 lines triggers
    ok, _ = should_trigger_treeshake(20000, cycle=30, state={"last_treeshake_lines": 15000, "last_treeshake_cycle": 5})
    assert ok

    # Cycle delta >= 25 but < 20,000 lines does not trigger
    ok, _ = should_trigger_treeshake(19999, cycle=30, state={"last_treeshake_lines": 15000, "last_treeshake_cycle": 5})
    assert not ok

    # Env var ENABLE_AUTO_TREESHAKE=0 disables maybe_auto_treeshake
    dead_lines = _padding_lines(15100)
    lib_path = tmp_path / "Verified_Library.lean"
    lib_path.write_text(
        f"import Mathlib\n\nlemma c1_big : True := by\n{dead_lines}\n  trivial\n\nlemma target_ok : True := trivial\n",
        encoding="utf-8",
    )
    monkeypatch.setenv("ENABLE_AUTO_TREESHAKE", "0")
    assert maybe_auto_treeshake(tmp_path, cycle=10, verify_lean=False) is None

    # Enabled: triggers, replaces, and persists archive/treeshake_state.json
    monkeypatch.setenv("ENABLE_AUTO_TREESHAKE", "1")
    res = maybe_auto_treeshake(
        tmp_path,
        cycle=10,
        min_pruned_lines=500,
        verify_lean=False,
    )
    assert res is not None
    assert res.replaced
    assert res.pruned_lines >= 15000

    state = load_treeshake_state(tmp_path)
    assert state["last_treeshake_cycle"] == 10
    assert state["last_treeshake_lines"] == res.new_lines
    assert state["last_replaced"] is True
    assert (tmp_path / "archive" / "treeshake_state.json").is_file()


def test_split_header_and_parse_docstrings_attached() -> None:
    src = """import Mathlib
open Nat

/-- Docstring for dead lemma -/
@[simp]
lemma dead_one : True := trivial

lemma target_keep : True := trivial
"""
    header, body = split_header_and_body(src)
    assert "import Mathlib" in header
    assert "open Nat" in header
    assert "/-- Docstring for dead lemma -/" in body

    blocks = parse_lean_blocks(body)
    decls = [b for b in blocks if b.kind == "decl"]
    assert len(decls) == 2
    assert decls[0].short_name == "dead_one"
    assert "/-- Docstring for dead lemma -/" in decls[0].text
    assert "@[simp]" in decls[0].text
    assert decls[1].short_name == "target_keep"
