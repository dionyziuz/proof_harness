"""Unit & live REPL-integration tests for core_engine.palomar_search and LeanKernel integration."""

from __future__ import annotations

import json
import os
from pathlib import Path

import pytest

from core_engine import (
    LeanKernel,
    cite_palomar_entry,
    format_palomar_attributions,
    load_palomar_attributions,
    read_palomar_lean,
    search_palomar_registry,
)
from core_engine.palomar_search import _http_get_text, classify_license, record_palomar_attribution


def test_license_classification() -> None:
    assert classify_license("MIT")[0] == "permissive"
    assert classify_license("Apache-2.0")[0] == "permissive"
    assert classify_license("CC0-1.0")[0] == "permissive"
    assert classify_license("GPL-3.0-only")[0] == "copyleft_caution"
    assert classify_license("AGPL-3.0")[0] == "copyleft_caution"
    assert classify_license("")[0] == "unknown"


def test_url_allowlist_blocks_arbitrary_hosts() -> None:
    with pytest.raises(ValueError, match="Disallowed Palomar fetch URL"):
        _http_get_text("https://example.com/secret")
    with pytest.raises(ValueError, match="Disallowed Palomar fetch URL"):
        _http_get_text("http://127.0.0.1:8000/internal")


def test_path_traversal_rejected_in_read_palomar_lean(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(
        "core_engine.palomar_search.get_palomar_entry",
        lambda pid, version=None: {
            "id": pid,
            "version": 1,
            "title": "Test",
            "source": {"repository": "owner/repo", "commit": "a" * 40, "license": {"detected_identifier": "MIT"}},
            "formalization": {"challenge_path": "Challenge.lean", "solution_path": "Solution.lean"},
        },
    )
    out1 = read_palomar_lean("PALOMAR-2026-10-21-000018", file="../../etc/passwd")
    assert "Invalid relative file path" in out1
    out2 = read_palomar_lean("PALOMAR-2026-10-21-000018", file="https://evil.com/x.lean")
    assert "Invalid relative file path" in out2


def test_attribution_persistence_monotonic_upgrade_and_export(tmp_path: Path) -> None:
    entry = {
        "id": "PALOMAR-2026-11-29-000052",
        "version": 1,
        "title": "Erdős Problem 243: iterated logarithms",
        "authors": [{"name": "F. E. Çıracıoğlu"}],
        "source": {
            "repository": "example/erdos243",
            "commit": "1234567890abcdef1234567890abcdef12345678",
            "license": {"detected_identifier": "MIT"},
        },
    }
    record_palomar_attribution(tmp_path, entry, file_path="Challenge.lean", usage="prior_art_check")
    record_palomar_attribution(tmp_path, entry, file_path="Solution.lean", usage="adapted_lemma", notes="Helper X")
    # Lower usage must NOT downgrade adapted_lemma
    record_palomar_attribution(tmp_path, entry, file_path="Challenge.lean", usage="prior_art_check")

    items = load_palomar_attributions(tmp_path)
    assert len(items) == 1
    assert items[0]["usage"] == "adapted_lemma"
    assert items[0]["files_read"] == ["Challenge.lean", "Solution.lean"]
    assert items[0]["notes"] == ["Helper X"]
    assert items[0]["license"] == "MIT"

    exported = format_palomar_attributions(tmp_path, fmt="all")
    assert "PALOMAR-2026-11-29-000052" in exported
    assert 'relationship: "adapts"' in exported
    assert r"\bibitem{PALOMAR20261129000052}" in exported


def test_env_disable_blocks_network(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("ENABLE_PALOMAR_SEARCH", "0")
    assert "disabled" in search_palomar_registry("erdos 243").lower()
    assert "disabled" in read_palomar_lean("PALOMAR-2026-10-21-000018").lower()


def test_lean_kernel_sandbox_preserves_model_isolation_and_allows_palomar(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("CONJECTURES_WORK_DIR", str(tmp_path))
    monkeypatch.setenv("ENABLE_PALOMAR_SEARCH", "1")

    # 1. LeanKernel with default allow_internet=False MUST still block raw model network imports
    k = LeanKernel()
    raw_net = k.execute("import urllib.request\nprint(urllib.request.urlopen('https://example.com'))")
    assert not raw_net.success
    assert "PROTOCOL" in (raw_net.error or "") or "SANDBOX" in (raw_net.error or "")

    # 2. All 5 Palomar tools exist in REPL namespace and survive kernel.reset()
    for tool_name in (
        "search_palomar_registry",
        "read_palomar_lean",
        "cite_palomar_entry",
        "list_palomar_attributions",
        "format_palomar_attributions",
    ):
        assert tool_name in k.namespace
    k.reset()
    assert "search_palomar_registry" in k.namespace

    # 3. Live Palomar search & read MUST succeed inside LeanKernel.execute() (proving socket guard exemption works!)
    res_search = k.execute("out = search_palomar_registry('erdos 257', limit=2)\nprint(out)")
    assert res_search.success, res_search.error
    assert "PALOMAR-" in res_search.stdout, res_search.stdout
    assert "SANDBOX" not in res_search.stdout, res_search.stdout

    res_read = k.execute("src = read_palomar_lean('PALOMAR-2026-10-21-000018', file='Challenge', max_lines=15)\nprint(src)")
    assert res_read.success, res_read.error
    assert "PALOMAR LEAN SOURCE" in res_read.stdout, res_read.stdout
    assert "Apache-2.0" in res_read.stdout, res_read.stdout

    # Verify automatic attribution file was written inside tmp_path
    attr_file = tmp_path / "palomar_attributions.json"
    assert attr_file.is_file()
    logged = json.loads(attr_file.read_text(encoding="utf-8"))
    assert len(logged) == 1 and logged[0]["palomar_id"] == "PALOMAR-2026-10-21-000018"

    # 4. After trusted host call exits, socket guard MUST be re-armed!
    res_after = k.execute("import socket")
    assert not res_after.success

    # 5. LeanKernel(allow_palomar=False) cleanly blocks Palomar for strict zero-leakage benchmarks
    k_off = LeanKernel(allow_palomar=False)
    res_off = k_off.execute("print(search_palomar_registry('erdos 257'))")
    assert res_off.success
    assert "disabled" in res_off.stdout.lower()
