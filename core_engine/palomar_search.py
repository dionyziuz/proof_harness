"""Domain-Agnostic Palomar Registry Lean 4 Search Engine with Automatic Provenance & Attribution.

Queries the public CC0 Palomar Registry API (https://data.palomar-registry.org/api/v1/results)
for machine-checked Lean 4 formalizations across all mathematical domains (number theory,
combinatorics, geometry, analysis, algebra, logic, theoretical computer science, etc.),
retrieves pinned GitHub Lean 4 source snippets (`Challenge.lean`, `Solution.lean`), and
automatically logs structured license & attribution metadata to `<work_dir>/palomar_attributions.json`
whenever any entry is inspected or adapted.

Environment controls:
  - `ENABLE_PALOMAR_SEARCH`: `"1"` (default) to enable; set `"0"` for offline / zero-leakage benchmarks.
  - `PALOMAR_TIMEOUT_SEC`: HTTP timeout in seconds (default `12.0`).
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import logging
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

logger = logging.getLogger(__name__)

PALOMAR_API_BASE = "https://data.palomar-registry.org"
PALOMAR_WEB_BASE = "https://palomar-registry.org"
USER_AGENT = "proof-harness/1.0 (https://github.com/dionyziuz/proof_harness)"

_CACHE_TTL_SEC = 600.0
_HTTP_CACHE: Dict[str, Tuple[float, Any]] = {}

_PERMISSIVE_LICENSES = {
    "MIT",
    "Apache-2.0",
    "BSD-2-Clause",
    "BSD-3-Clause",
    "ISC",
    "CC0-1.0",
    "Unlicense",
    "0BSD",
}
_USAGE_RANK = {
    "prior_art_check": 0,
    "technique_inspiration": 1,
    "adapted_lemma": 2,
}


def is_palomar_search_enabled() -> bool:
    """Returns True unless `ENABLE_PALOMAR_SEARCH` is explicitly disabled (`0`/`false`/`off`)."""
    val = os.getenv("ENABLE_PALOMAR_SEARCH", "1").strip().lower()
    return val not in {"0", "false", "no", "off", "disabled"}


def _timeout_sec() -> float:
    try:
        return max(2.0, min(60.0, float(os.getenv("PALOMAR_TIMEOUT_SEC", "12.0"))))
    except ValueError:
        return 12.0


_ALLOWED_URL_PREFIXES = (
    "https://data.palomar-registry.org/",
    "https://raw.githubusercontent.com/",
)


def _http_get_text(url: str) -> str:
    if not any(url.startswith(p) for p in _ALLOWED_URL_PREFIXES):
        raise ValueError(f"Disallowed Palomar fetch URL host: {url!r}")
    now = time.monotonic()
    cached = _HTTP_CACHE.get(url)
    if cached and (now - cached[0]) < _CACHE_TTL_SEC:
        return cached[1]
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        from .kernel import trusted_host_network_call
    except Exception:
        from contextlib import nullcontext as trusted_host_network_call  # type: ignore[assignment]
    with trusted_host_network_call():
        with urllib.request.urlopen(req, timeout=_timeout_sec()) as resp:
            text = resp.read().decode("utf-8", errors="replace")
    _HTTP_CACHE[url] = (now, text)
    return text


def _http_get_json(url: str) -> Any:
    return json.loads(_http_get_text(url))


def classify_license(spdx: str) -> Tuple[str, str]:
    """Classifies an SPDX license identifier for safe Lean lemma adaptation."""
    clean = (spdx or "").strip()
    if not clean:
        return ("unknown", "License not detected — treat as read-only inspiration until verified.")
    if clean in _PERMISSIVE_LICENSES:
        return (
            "permissive",
            f"Permissive ({clean}): ideas and adapted helper lemmas permitted WITH attribution & license notice.",
        )
    if any(clean.startswith(p) for p in ("GPL", "AGPL", "LGPL", "MPL", "EUPL", "CC-BY-SA")):
        return (
            "copyleft_caution",
            f"Copyleft ({clean}): do NOT copy code verbatim into MIT/Apache repos; use only for high-level mathematical ideas and cite.",
        )
    return (
        "verify",
        f"License ({clean}): verify compatibility before adapting code; cite as prior art.",
    )


def _extract_authors(entry: Dict[str, Any]) -> List[str]:
    out: List[str] = []
    for a in entry.get("authors") or []:
        if isinstance(a, dict) and a.get("name"):
            out.append(str(a["name"]).strip())
        elif isinstance(a, str) and a.strip():
            out.append(a.strip())
    return out


def _extract_license(entry: Dict[str, Any]) -> str:
    src = entry.get("source") or {}
    lic = src.get("license")
    if isinstance(lic, dict):
        return str(lic.get("detected_identifier") or lic.get("declared_identifier") or "").strip()
    if isinstance(lic, str):
        return lic.strip()
    return ""


def get_palomar_entry(palomar_id: str, version: Optional[int] = None) -> Dict[str, Any]:
    """Fetches the complete Palomar Registry JSON record for `palomar_id` (e.g. PALOMAR-2026-11-29-000052)."""
    pid = palomar_id.strip()
    if not re.fullmatch(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}", pid):
        raise ValueError(f"Invalid Palomar ID format: {pid!r} (expected PALOMAR-YYYY-MM-DD-NNNNNN)")
    if version is None:
        search_url = f"{PALOMAR_API_BASE}/api/v1/results?{urllib.parse.urlencode({'id': pid})}"
        res = _http_get_json(search_url)
        entries = res.get("entries") or []
        if not entries:
            raise LookupError(f"Palomar entry not found: {pid}")
        version = int(entries[0].get("version", 1))
    entry_url = f"{PALOMAR_API_BASE}/entries/{pid}-v{int(version)}.json"
    return _http_get_json(entry_url)


def _attribution_path(work_dir: Path) -> Path:
    return Path(work_dir) / "palomar_attributions.json"


def load_palomar_attributions(work_dir: Optional[Path]) -> List[Dict[str, Any]]:
    if work_dir is None:
        return []
    p = _attribution_path(work_dir)
    if not p.is_file():
        return []
    try:
        data = json.loads(p.read_text(encoding="utf-8"))
        return data if isinstance(data, list) else []
    except Exception:
        return []


def record_palomar_attribution(
    work_dir: Optional[Path],
    entry: Dict[str, Any],
    *,
    file_path: str = "",
    usage: str = "technique_inspiration",
    notes: str = "",
) -> Dict[str, Any]:
    """Persists/updates a structured provenance & attribution record in `<work_dir>/palomar_attributions.json`."""
    pid = str(entry.get("id", "")).strip()
    ver = int(entry.get("version", 1))
    src = entry.get("source") or {}
    spdx = _extract_license(entry)
    lic_class, lic_note = classify_license(spdx)
    authors = _extract_authors(entry)
    repo = str(src.get("repository", "")).strip()
    commit = str(src.get("commit", "")).strip()
    palomar_url = f"{PALOMAR_WEB_BASE}/entry.html?id={pid}&version={ver}"
    usage_norm = usage if usage in _USAGE_RANK else "technique_inspiration"

    record: Dict[str, Any] = {
        "palomar_id": pid,
        "version": ver,
        "title": str(entry.get("title", "")).strip(),
        "authors": authors,
        "license": spdx or "UNKNOWN",
        "license_class": lic_class,
        "license_guidance": lic_note,
        "repository": repo,
        "repository_url": str(src.get("repository_url") or (f"https://github.com/{repo}" if repo else "")),
        "commit": commit,
        "palomar_url": palomar_url,
        "usage": usage_norm,
        "files_read": [file_path] if file_path else [],
        "notes": [notes.strip()] if notes.strip() else [],
        "last_accessed_utc": _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }

    if work_dir is None:
        return record

    try:
        Path(work_dir).mkdir(parents=True, exist_ok=True)
        existing = load_palomar_attributions(work_dir)
        merged = False
        for item in existing:
            if item.get("palomar_id") == pid and int(item.get("version", 1)) == ver:
                # Upgrade usage monotonically (prior_art_check < technique_inspiration < adapted_lemma)
                old_u = item.get("usage", "prior_art_check")
                if _USAGE_RANK.get(usage_norm, 1) > _USAGE_RANK.get(old_u, 0):
                    item["usage"] = usage_norm
                if file_path and file_path not in item.setdefault("files_read", []):
                    item["files_read"].append(file_path)
                if notes.strip() and notes.strip() not in item.setdefault("notes", []):
                    item["notes"].append(notes.strip())
                item["last_accessed_utc"] = record["last_accessed_utc"]
                record = item
                merged = True
                break
        if not merged:
            existing.append(record)
        _attribution_path(work_dir).write_text(
            json.dumps(existing, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
    except Exception as exc:
        logger.warning("Failed to write palomar_attributions.json: %s", exc)
    return record


def search_palomar_registry(
    query: str,
    *,
    arxiv: str = "",
    msc: str = "",
    trust: str = "high",
    limit: int = 10,
    work_dir: Optional[Path] = None,
) -> str:
    """Searches Palomar Registry (https://data.palomar-registry.org/api/v1/results) for verified Lean 4 proofs.

    Returns a compact, LLM-ready summary with Palomar IDs, titles, authors, theorem names,
    abstracts, and `read_palomar_lean(...)` instructions. Never raises on network failure.
    """
    if not is_palomar_search_enabled():
        return "[Palomar Search disabled via ENABLE_PALOMAR_SEARCH=0]"

    q = (query or "").strip()
    params: Dict[str, str] = {}
    if q:
        params["q"] = q[:1000]
    if arxiv.strip():
        params["arxiv"] = arxiv.strip()
    if msc.strip():
        params["msc"] = msc.strip()
    if trust.strip() in {"all", "high", "qualified"}:
        params["trust"] = trust.strip()
    if not params:
        return "Provide at least one search filter (`query`, `arxiv`, or `msc`)."

    url = f"{PALOMAR_API_BASE}/api/v1/results?{urllib.parse.urlencode(params)}"
    try:
        data = _http_get_json(url)
    except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError) as exc:
        return f"[Palomar Search unavailable (offline/network error): {exc}]"

    entries = data.get("entries") or []
    totals = data.get("totals") or {}
    capped = entries[: max(1, min(int(limit), 25))]

    if not capped:
        return (
            f"No Palomar Registry matches for {params} "
            f"(registry totals: {totals.get('results', '?')} results across {totals.get('projects', '?')} projects)."
        )

    lines = [
        f"=== PALOMAR REGISTRY SEARCH ({len(capped)} shown of {len(entries)} on page; "
        f"registry totals: {totals.get('results', '?')} results / {totals.get('projects', '?')} projects) ==="
    ]
    for i, e in enumerate(capped, 1):
        pid = e.get("id", "?")
        ver = e.get("version", 1)
        title = e.get("title", "").strip()
        authors = ", ".join(_extract_authors(e)) or "Unknown"
        cls = e.get("classification") or {}
        cats = ", ".join((cls.get("arxiv") or []) + (cls.get("msc2020") or []))
        trust_lvl = (e.get("trust") or {}).get("level") if isinstance(e.get("trust"), dict) else e.get("trust", "")
        thms = (e.get("formalization") or {}).get("theorem_names") or []
        thm_preview = ", ".join(thms[:5]) + (f" (+{len(thms) - 5} more)" if len(thms) > 5 else "")
        abst = re.sub(r"\s+", " ", str(e.get("abstract", ""))).strip()[:280]
        lines.append(
            f"{i}. [{pid} v{ver} | trust={trust_lvl} | {cats}] {title}\n"
            f"   Authors: {authors}\n"
            f"   Theorems ({len(thms)}): {thm_preview}\n"
            f"   Summary: {abst}{'...' if len(str(e.get('abstract', ''))) > 280 else ''}"
        )
        if work_dir is not None and i <= 3:
            # Record top prior-art hits silently only when explicitly reading; keep search lightweight
            pass

    lines.append(
        "\nTo inspect verified Lean 4 statements or proofs (with automatic license & attribution logging), call:\n"
        "  read_palomar_lean('PALOMAR-YYYY-MM-DD-NNNNNN', file='Challenge', start_line=1, max_lines=140)\n"
        "  read_palomar_lean('PALOMAR-YYYY-MM-DD-NNNNNN', file='Solution', start_line=1, max_lines=140)"
    )
    return "\n".join(lines)


def read_palomar_lean(
    palomar_id: str,
    *,
    file: str = "Challenge",
    start_line: int = 1,
    max_lines: int = 140,
    work_dir: Optional[Path] = None,
    usage: str = "technique_inspiration",
    notes: str = "",
) -> str:
    """Fetches a pinned Lean 4 source file (`Challenge`, `Solution`, or relative `.lean` path) from a Palomar entry.

    Automatically records license & attribution provenance to `<work_dir>/palomar_attributions.json`
    and prepends a clear attribution & license notice to the returned snippet.
    """
    if not is_palomar_search_enabled():
        return "[Palomar Search disabled via ENABLE_PALOMAR_SEARCH=0]"

    try:
        entry = get_palomar_entry(palomar_id)
    except Exception as exc:
        return f"[Palomar entry lookup failed for {palomar_id!r}: {exc}]"

    src = entry.get("source") or {}
    form = entry.get("formalization") or {}
    repo = str(src.get("repository", "")).strip()
    commit = str(src.get("commit", "")).strip()
    if not repo or not commit:
        return f"[Palomar entry {palomar_id} lacks pinned repository/commit metadata]"

    fl = (file or "Challenge").strip()
    if fl.lower() in {"challenge", "challenge.lean"}:
        rel_path = str(form.get("challenge_path") or "Challenge.lean")
    elif fl.lower() in {"solution", "solution.lean"}:
        rel_path = str(form.get("solution_path") or "Solution.lean")
    else:
        if "://" in fl or "\\" in fl or ".." in Path(fl).parts or fl.startswith("/"):
            return f"[Invalid relative file path for read_palomar_lean: {fl!r}]"
        rel_path = fl.lstrip("/")

    # Handle project_path prefix if challenge_path/solution_path isn't already prefixed
    proj_path = str(src.get("project_path") or "").strip().strip("/")
    if proj_path and not rel_path.startswith(proj_path + "/"):
        # Try with project_path first if needed; raw GitHub fetch will confirm
        candidate_paths = [rel_path, f"{proj_path}/{rel_path}"]
    else:
        candidate_paths = [rel_path]

    raw_text: Optional[str] = None
    used_path = rel_path
    last_err: Optional[Exception] = None
    for cand in candidate_paths:
        raw_url = f"https://raw.githubusercontent.com/{repo}/{commit}/{cand}"
        try:
            raw_text = _http_get_text(raw_url)
            used_path = cand
            break
        except Exception as exc:
            last_err = exc

    if raw_text is None:
        return f"[Failed to fetch {rel_path} from {repo}@{commit[:12]}: {last_err}]"

    # Log provenance & attribution automatically
    rec = record_palomar_attribution(
        work_dir,
        entry,
        file_path=used_path,
        usage=usage,
        notes=notes,
    )

    all_lines = raw_text.splitlines()
    total = len(all_lines)
    s_idx = max(0, int(start_line) - 1)
    count = max(1, min(int(max_lines), 220))
    chunk = all_lines[s_idx : s_idx + count]
    numbered = "\n".join(f"{s_idx + idx + 1:5d}: {ln}" for idx, ln in enumerate(chunk))

    authors = ", ".join(rec["authors"]) or "Unknown"
    header = (
        f"=== PALOMAR LEAN SOURCE: {rec['palomar_id']} v{rec['version']} ({used_path}, lines {s_idx + 1}-{s_idx + len(chunk)} of {total}) ===\n"
        f"Title: {rec['title']}\n"
        f"Authors: {authors} | License: {rec['license']} ({rec['license_class']})\n"
        f"Pinned source: https://github.com/{repo}/blob/{commit}/{used_path}\n"
        f"License guidance: {rec['license_guidance']}\n"
        f"Attribution logged automatically to palomar_attributions.json (usage={rec['usage']}).\n"
        f"------------------------------------------------------------------------\n"
    )
    return header + numbered


def cite_palomar_entry(
    palomar_id: str,
    *,
    usage: str = "adapted_lemma",
    notes: str = "",
    work_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    """Explicitly records/upgrades a Palomar citation (e.g., when adapting a lemma or technique)."""
    entry = get_palomar_entry(palomar_id)
    return record_palomar_attribution(work_dir, entry, usage=usage, notes=notes)


def format_palomar_attributions(work_dir: Path, fmt: str = "all") -> str:
    """Formats logged Palomar attributions as Lean comments, `formalization.yaml` entries, and/or LaTeX `\\bibitem`s."""
    items = load_palomar_attributions(work_dir)
    if not items:
        return "No Palomar Registry entries have been consulted or attributed in this campaign."

    parts: List[str] = []
    if fmt in {"all", "lean"}:
        lean_lines = ["/-! ### Palomar Registry Attributions"]
        for it in items:
            auth = ", ".join(it.get("authors") or []) or "Unknown"
            lean_lines.append(
                f"- `{it['palomar_id']}` (v{it['version']}): *{it['title']}* by {auth} "
                f"(License: `{it['license']}`, usage: `{it['usage']}`, "
                f"`{it['repository']}@{it['commit'][:12]}`, {it['palomar_url']})."
            )
            for note in it.get("notes") or []:
                lean_lines.append(f"  Note: {note}")
        lean_lines.append("-/")
        parts.append("\n".join(lean_lines))

    if fmt in {"all", "yaml"}:
        yaml_lines = ["# Paste under `related_formalizations:` in formalization.yaml:"]
        for it in items:
            rel = "adapts" if it.get("usage") == "adapted_lemma" else "independent"
            auth = ", ".join(it.get("authors") or []) or "Unknown"
            yaml_lines.append(
                f'  - id: "{it["palomar_url"]}"\n'
                f'    relationship: "{rel}"\n'
                f'    note: "{it["palomar_id"]} ({auth}, {it["license"]}): {it["title"]} [usage: {it["usage"]}]"'
            )
        parts.append("\n".join(yaml_lines))

    if fmt in {"all", "bibtex"}:
        bib_lines = ["% Paste into \\begin{thebibliography}:"]
        for it in items:
            auth = ", ".join(it.get("authors") or []) or "Unknown"
            key = re.sub(r"[^A-Za-z0-9]", "", it["palomar_id"])
            year = it["palomar_id"].split("-")[1] if "-" in it["palomar_id"] else "2026"
            bib_lines.append(
                f"\\bibitem{{{key}}}\n"
                f"{auth},\n"
                f"\\emph{{{it['title']}}},\n"
                f"Palomar Registry entry \\texttt{{{it['palomar_id']}}} ({year}), "
                f"\\url{{{it['palomar_url']}}}."
            )
        parts.append("\n".join(bib_lines))

    return "\n\n".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description="Search Palomar Registry Lean 4 proofs with automatic attribution.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_search = sub.add_parser("search", help="Search Palomar Registry entries")
    p_search.add_argument("query", help="Search query (e.g. 'erdos 257' or 'sidon sumset')")
    p_search.add_argument("--arxiv", default="", help="arXiv category filter (e.g. math.NT, math.CO)")
    p_search.add_argument("--msc", default="", help="MSC2020 prefix filter (e.g. 11J72)")
    p_search.add_argument("--trust", default="high", choices=["all", "high", "qualified"])
    p_search.add_argument("--limit", type=int, default=10)

    p_read = sub.add_parser("read", help="Read pinned Lean 4 source from a Palomar entry")
    p_read.add_argument("palomar_id", help="Palomar ID (PALOMAR-YYYY-MM-DD-NNNNNN)")
    p_read.add_argument("--file", default="Challenge", help="Challenge, Solution, or relative .lean path")
    p_read.add_argument("--start-line", type=int, default=1)
    p_read.add_argument("--max-lines", type=int, default=120)
    p_read.add_argument("--work-dir", default="", help="Optional campaign dir to log palomar_attributions.json")
    p_read.add_argument("--usage", default="technique_inspiration", choices=["prior_art_check", "technique_inspiration", "adapted_lemma"])

    p_attr = sub.add_parser("attributions", help="Export logged Palomar attributions")
    p_attr.add_argument("work_dir", help="Campaign directory containing palomar_attributions.json")
    p_attr.add_argument("--fmt", default="all", choices=["all", "lean", "yaml", "bibtex"])

    args = parser.parse_args()
    if args.cmd == "search":
        print(search_palomar_registry(args.query, arxiv=args.arxiv, msc=args.msc, trust=args.trust, limit=args.limit))
    elif args.cmd == "read":
        wdir = Path(args.work_dir) if args.work_dir else None
        print(read_palomar_lean(args.palomar_id, file=args.file, start_line=args.start_line, max_lines=args.max_lines, work_dir=wdir, usage=args.usage))
    elif args.cmd == "attributions":
        print(format_palomar_attributions(Path(args.work_dir), fmt=args.fmt))


if __name__ == "__main__":
    main()
