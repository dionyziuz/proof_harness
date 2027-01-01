#!/usr/bin/env python3
"""Configurable Public Campaign Runner for `proof_harness`.

Provides:
1. Config-driven campaign schema (`EndpointConfig`, `SupervisorPolicy`,
   `CampaignConfig`) with JSON/YAML serialization and zero hardcoded secrets
   or personal paths.
2. `CampaignManager` for creating, cloning examples, starting/stopping managed
   proving subprocesses, reading live logs & `STRATEGIC_SYNTHESIS.md`,
   computing `Verified_Library.lean` metrics, running pre-Cycle-1 preflight
   (`scripts/preflight_challenge.py`), triggering fail-safe tree-shaking
   (`core_engine/tree_shaker.py`), and editing `STEERING_GUIDANCE.md`.
3. Self-contained CLI entrypoint (`python -m core_engine.campaign_runner`)
   supporting:
   - `lean_loop`: Full autonomous proving loop with preflight, LeanProver,
     subgoal cache, `EVOLVE-VALUE`, stall-triggered diversity branching,
     strategic synthesis, auto tree-shaking, and end-of-tranche deep audit.
   - `mock` / `--dry-run`: Fast deterministic simulation mode for automated
     testing and UI walkthroughs without external LLM calls.
   - `custom`: Pluggable external command execution.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple
import urllib.error
import urllib.request

try:
    import yaml  # type: ignore
except ImportError:
    yaml = None

PROJECT_ROOT = Path(__file__).resolve().parent.parent
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from core_engine.library_aggregator import (
    aggregate_library,
    compute_milestone_progress,
    prewarm_preloaded_olean,
    resolve_library_file,
    resolve_task_file,
)
from core_engine.steering_auditor import (
    DEFAULT_BASE_URL as DEFAULT_AUDITOR_BASE_URL,
    detect_latest_cycle,
    resolve_provider_family,
    run_steering_audit,
)
from core_engine.tree_shaker import (
    DEFAULT_RECENT_CYCLES,
    TreeShakeResult,
    is_auto_treeshake_enabled,
    load_treeshake_state,
    maybe_auto_treeshake,
    should_trigger_treeshake,
    strip_lean_comments_and_strings,
    tree_shake_library,
)

DEFAULT_VALIDATOR_ROOT = Path(
    os.environ.get(
        "CONJECTURES_VALIDATOR_ROOT",
        str(Path.home() / ".cache" / "conjectures" / "verifier" / "conjectures-validator"),
    )
)
DEFAULT_CAMPAIGNS_ROOT = Path(
    os.environ.get(
        "PROOF_HARNESS_CAMPAIGNS_DIR",
        str(PROJECT_ROOT / "data" / "web" / "campaigns"),
    )
)
DEFAULT_EXAMPLES_ROOT = PROJECT_ROOT / "examples"

_SAFE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,63}$")
_SAFE_BACKUP_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}\.md$")
_HOST_KEY_ENV_VARS = (
    "OPENAI_API_KEY",
    "PROVER_API_KEY",
    "SYNTHESIZER_API_KEY",
    "AUDITOR_API_KEY",
    "ANTHROPIC_API_KEY",
    "GEMINI_API_KEY",
    "GOOGLE_API_KEY",
    "DEEPSEEK_API_KEY",
    "OPENROUTER_API_KEY",
    "XAI_API_KEY",
    "TOGETHER_API_KEY",
    "GROQ_API_KEY",
)
_LEAN_DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_LEAN_DECL_SIG_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)


class ConcurrencyLimitError(RuntimeError):
    """Raised when a user exceeds host safety concurrency guardrails."""
_CHALLENGE_THEOREM_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
    re.MULTILINE,
)
_SORRY_WORD_RE = re.compile(r"\b(sorry|admit|sorryAx)\b")


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _sanitize_campaign_id(raw_id: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_-]+", "_", (raw_id or "").strip()).strip("_-")
    if not cleaned:
        cleaned = f"campaign_{int(time.time())}"
    if not _SAFE_ID_RE.match(cleaned):
        cleaned = f"c_{cleaned[:60]}"
    return cleaned


def _validate_existing_id(campaign_id: str) -> str:
    if not campaign_id or not _SAFE_ID_RE.match(campaign_id):
        raise ValueError(f"Invalid campaign_id: {campaign_id!r}")
    return campaign_id


@dataclass
class EndpointConfig:
    """OpenAI-compatible LLM endpoint configuration (no raw secrets stored)."""

    base_url: str = "http://127.0.0.1:8000/v1"
    api_key_env: str = "OPENAI_API_KEY"
    model: str = "default"
    timeout_seconds: float = 300.0

    def resolve_api_key(self) -> str:
        env_name = (self.api_key_env or "").strip()
        if not env_name:
            return ""
        return os.environ.get(env_name, "")

    @classmethod
    def from_dict(cls, data: Optional[Dict[str, Any]], default: Optional["EndpointConfig"] = None) -> "EndpointConfig":
        base = default or cls()
        if not isinstance(data, dict):
            return cls(
                base_url=base.base_url,
                api_key_env=base.api_key_env,
                model=base.model,
                timeout_seconds=base.timeout_seconds,
            )
        return cls(
            base_url=str(data.get("base_url", base.base_url)),
            api_key_env=str(data.get("api_key_env", base.api_key_env)),
            model=str(data.get("model", base.model)),
            timeout_seconds=float(data.get("timeout_seconds", base.timeout_seconds)),
        )


@dataclass
class SupervisorPolicy:
    """Autonomous loop & supervisor governance policy."""

    tier: str = "medium"  # "low" | "medium" | "high"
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

    def __post_init__(self) -> None:
        if self.tier not in ("low", "standard", "medium", "high", "claude_medium", "claude_high"):
            self.tier = "medium"
        self.cycles = max(1, int(self.cycles))
        self.iterations_per_cycle = max(1, int(self.iterations_per_cycle))
        self.repair_attempts = max(0, int(self.repair_attempts))
        self.max_rss_gb = max(1.0, float(self.max_rss_gb))
        self.stall_threshold = max(1, int(self.stall_threshold))

    @classmethod
    def from_dict(cls, data: Optional[Dict[str, Any]]) -> "SupervisorPolicy":
        if not isinstance(data, dict):
            return cls()
        defaults = cls()
        return cls(
            tier=str(data.get("tier", defaults.tier)),
            cycles=int(data.get("cycles", defaults.cycles)),
            iterations_per_cycle=int(data.get("iterations_per_cycle", defaults.iterations_per_cycle)),
            repair_attempts=int(data.get("repair_attempts", defaults.repair_attempts)),
            max_rss_gb=float(data.get("max_rss_gb", defaults.max_rss_gb)),
            enable_diversity_branching=bool(
                data.get("enable_diversity_branching", defaults.enable_diversity_branching)
            ),
            enable_auto_treeshake=bool(
                data.get("enable_auto_treeshake", defaults.enable_auto_treeshake)
            ),
            enable_tranche_audit=bool(
                data.get("enable_tranche_audit", defaults.enable_tranche_audit)
            ),
            enable_subgoal_cache=bool(
                data.get("enable_subgoal_cache", defaults.enable_subgoal_cache)
            ),
            enable_evolve_value=bool(
                data.get("enable_evolve_value", defaults.enable_evolve_value)
            ),
            enable_preflight=bool(
                data.get("enable_preflight", defaults.enable_preflight)
            ),
            enable_palomar_search=bool(
                data.get("enable_palomar_search", defaults.enable_palomar_search)
            ),
            stall_threshold=int(data.get("stall_threshold", defaults.stall_threshold)),
            allow_overtime=bool(data.get("allow_overtime", defaults.allow_overtime)),
            pause_after_cycle=bool(data.get("pause_after_cycle", defaults.pause_after_cycle)),
        )


@dataclass
class CampaignConfig:
    """Top-level self-hostable campaign configuration (JSON or YAML)."""

    campaign_id: str
    name: str
    description: str = ""
    prover: EndpointConfig = field(
        default_factory=lambda: EndpointConfig(
            base_url="http://127.0.0.1:8000/v1",
            api_key_env="PROVER_API_KEY",
            model="default",
            timeout_seconds=300.0,
        )
    )
    synthesizer: EndpointConfig = field(
        default_factory=lambda: EndpointConfig(
            base_url="https://api.openai.com/v1",
            api_key_env="SYNTHESIZER_API_KEY",
            model="gpt-4o-mini",
            timeout_seconds=180.0,
        )
    )
    auditor: EndpointConfig = field(
        default_factory=lambda: EndpointConfig(
            base_url="https://api.openai.com/v1",
            api_key_env="AUDITOR_API_KEY",
            model="gpt-4o",
            timeout_seconds=300.0,
        )
    )
    supervisor: SupervisorPolicy = field(default_factory=SupervisorPolicy)
    validator_root: str = ""
    backend_mode: str = "lean_loop"  # "lean_loop" | "mock" | "custom"
    custom_command: Optional[List[str]] = None

    def resolved_validator_root(self) -> Path:
        if self.validator_root and self.validator_root.strip():
            return Path(self.validator_root).expanduser()
        return DEFAULT_VALIDATOR_ROOT

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> "CampaignConfig":
        cid = _sanitize_campaign_id(str(data.get("campaign_id") or data.get("name") or "campaign"))
        defaults = cls(campaign_id=cid, name=str(data.get("name") or cid))
        custom_cmd = data.get("custom_command")
        if isinstance(custom_cmd, list):
            custom_cmd = [str(x) for x in custom_cmd]
        else:
            custom_cmd = None
        backend_mode = str(data.get("backend_mode", defaults.backend_mode))
        if backend_mode not in ("lean_loop", "mock", "custom"):
            backend_mode = "lean_loop"
        return cls(
            campaign_id=cid,
            name=str(data.get("name") or cid),
            description=str(data.get("description") or ""),
            prover=EndpointConfig.from_dict(data.get("prover"), defaults.prover),
            synthesizer=EndpointConfig.from_dict(data.get("synthesizer"), defaults.synthesizer),
            auditor=EndpointConfig.from_dict(data.get("auditor"), defaults.auditor),
            supervisor=SupervisorPolicy.from_dict(data.get("supervisor")),
            validator_root=str(data.get("validator_root") or ""),
            backend_mode=backend_mode,
            custom_command=custom_cmd,
        )

    def save(self, path: Path) -> Path:
        path = Path(path)
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = self.to_dict()
        if path.suffix.lower() in (".yaml", ".yml"):
            if yaml is None:
                raise RuntimeError("PyYAML is not installed; cannot save YAML config.")
            path.write_text(yaml.safe_dump(payload, sort_keys=False), encoding="utf-8")
        else:
            path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        return path

    @classmethod
    def load(cls, path: Path) -> "CampaignConfig":
        path = Path(path)
        raw = path.read_text(encoding="utf-8")
        if path.suffix.lower() in (".yaml", ".yml"):
            if yaml is None:
                raise RuntimeError("PyYAML is not installed; cannot load YAML config.")
            data = yaml.safe_load(raw) or {}
        else:
            data = json.loads(raw)
        if not isinstance(data, dict):
            raise ValueError(f"Expected mapping in campaign config: {path}")
        return cls.from_dict(data)


def extract_theorem_names(challenge_src: str) -> List[str]:
    """Extracts top-level `theorem`/`lemma` names from a Lean 4 `Challenge.lean`."""
    stripped = strip_lean_comments_and_strings(challenge_src)
    names: List[str] = []
    seen = set()
    for m in _CHALLENGE_THEOREM_RE.finditer(stripped):
        nm = m.group(1)
        if nm and nm not in seen:
            seen.add(nm)
            names.append(nm)
    return names


def sync_task_bundle(work_dir: Path, campaign_id: str, challenge_src: str) -> Path:
    """Ensures `work_dir/task_bundle/{Challenge.lean, manifest.json, custom_bundle.json}` exist."""
    bundle_dir = work_dir / "task_bundle"
    bundle_dir.mkdir(parents=True, exist_ok=True)
    (work_dir / "Challenge.lean").write_text(challenge_src, encoding="utf-8")
    (bundle_dir / "Challenge.lean").write_text(challenge_src, encoding="utf-8")

    theorem_names = extract_theorem_names(challenge_src)
    if not theorem_names:
        theorem_names = ["target"]

    manifest = {
        "task_id": campaign_id,
        "theorem_names": theorem_names,
        "challenge_file": "Challenge.lean",
    }
    (bundle_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    custom_bundle = {
        "campaign_id": campaign_id,
        "source": "proof_harness_web",
        "created_at": _utc_now(),
    }
    (bundle_dir / "custom_bundle.json").write_text(
        json.dumps(custom_bundle, indent=2) + "\n", encoding="utf-8"
    )
    return bundle_dir


def parse_library_metrics(work_dir: Path) -> Dict[str, Any]:
    """Computes verified declaration count, line count, and closed target count."""
    lib_path = work_dir / "Verified_Library.lean"
    challenge_path = work_dir / "Challenge.lean"
    if not challenge_path.is_file():
        challenge_path = work_dir / "task_bundle" / "Challenge.lean"

    target_names: List[str] = []
    if challenge_path.is_file():
        target_names = extract_theorem_names(challenge_path.read_text(encoding="utf-8", errors="replace"))

    if not lib_path.is_file():
        return {
            "library_lines": 0,
            "verified_decls": 0,
            "total_targets": len(target_names),
            "closed_targets": 0,
            "closed_target_names": [],
            "target_names": target_names,
        }

    lib_text = lib_path.read_text(encoding="utf-8", errors="replace")
    lib_lines = len(lib_text.splitlines())
    stripped = strip_lean_comments_and_strings(lib_text)
    decl_names = _LEAN_DECL_RE.findall(stripped)

    # Identify closed targets: declared in Verified_Library.lean and no `sorry` in library body
    # (or specifically in their declaration block).
    decl_set = set(decl_names)
    has_any_sorry = bool(_SORRY_WORD_RE.search(stripped))
    closed_names: List[str] = []
    if not has_any_sorry:
        closed_names = [t for t in target_names if t in decl_set]
    else:
        # Per-block check when library contains partial drafts
        for t in target_names:
            m = re.search(
                rf"^(?:(?:private|protected|noncomputable|partial)\s+)*(?:theorem|lemma)\s+{re.escape(t)}\b.*?(?=^(?:theorem|lemma|def|abbrev|structure|inductive|end|namespace)\b|\Z)",
                stripped,
                flags=re.MULTILINE | re.DOTALL,
            )
            if m and not _SORRY_WORD_RE.search(m.group(0)):
                closed_names.append(t)

    return {
        "library_lines": lib_lines,
        "verified_decls": len(decl_names),
        "total_targets": len(target_names),
        "closed_targets": len(closed_names),
        "closed_target_names": closed_names,
        "target_names": target_names,
    }


# ---------------------------------------------------------------------------
# Pure-Provider Synthesis Ladder, WIRING Mode & Smart Resume Helpers
# ---------------------------------------------------------------------------


def build_synthesis_ladder(
    primary_model: str,
    *,
    fast_final_sync: bool = False,
    include_carbon: bool = False,
    xhigh_timeout: int = 1200,
    carbon_timeout: int = 900,
    high_timeout: int = 600,
    medium_timeout: int = 180,
) -> List[Tuple[str, int]]:
    """Constructs a strictly pure-provider synthesis fallback ladder.

    Provider Isolation Guarantee:
    - `claude-*` stays strictly on Claude models (NEVER falls back to any `gemini-*` model).
    - `gemini-*` stays strictly on Gemini models (NEVER falls back to any `claude-*` model).
    - `muse-*`, `qwen-*`, and custom/BYOK models stay strictly on their own model/provider.
    """
    primary = (primary_model or "gemini-4-neon-high").strip()
    primary_lower = primary.lower()
    family = resolve_provider_family(primary_lower)
    ladder: List[Tuple[str, int]] = []

    if family == "claude":
        if fast_final_sync:
            ladder.extend(
                [
                    ("claude-sonnet-5-5-high", medium_timeout),
                    ("claude-sonnet-5-5-medium", 180),
                ]
            )
        else:
            ladder.append((primary, high_timeout))
            if primary_lower != "claude-sonnet-5-5-high":
                ladder.append(("claude-sonnet-5-5-high", medium_timeout))
            if primary_lower != "claude-sonnet-5-5-medium":
                ladder.append(("claude-sonnet-5-5-medium", 180))
        return ladder

    if family == "gemini":
        if fast_final_sync:
            ladder.extend(
                [
                    ("gemini-4-neon-medium", medium_timeout),
                    ("gemini-4-neon-low", 120),
                    ("gemini-4-hydrogen-high", 300),
                ]
            )
            return ladder
        if primary_lower == "gemini-4-neon-xhigh":
            ladder.append(("gemini-4-neon-xhigh", xhigh_timeout))
        if include_carbon:
            ladder.append(("gemini-4-carbon-high", carbon_timeout))
        if primary_lower != "gemini-4-neon-medium":
            ladder.append(("gemini-4-neon-high", high_timeout))
        ladder.extend(
            [
                ("gemini-4-neon-medium", medium_timeout),
                ("gemini-4-neon-low", 120),
                ("gemini-4-hydrogen-high", 300),
            ]
        )
        # Deduplicate while preserving order
        seen: set[str] = set()
        deduped: List[Tuple[str, int]] = []
        for m, t in ladder:
            if m not in seen:
                seen.add(m)
                deduped.append((m, t))
        return deduped

    # Pure-provider isolation for muse-*, qwen-*, and custom/BYOK OpenAI-compatible models
    return [(primary, medium_timeout if fast_final_sync else high_timeout)]


def detect_cycle_mode(
    work_dir: Path,
    cycle: int = 0,
    *,
    task_file: Optional[Path] = None,
) -> Tuple[str, str]:
    """Detects whether the upcoming cycle should run in `wiring` or `standard` (PROVING) mode.

    Priority order:
    1. `TACTICAL_STEERING.md` explicit `CYCLE_MODE: WIRING|STANDARD|PROVING`
    2. `STEERING_GUIDANCE.md` explicit `CYCLE_MODE: WIRING|STANDARD|PROVING`
    3. New-project guardrail for implicit triggers (`1 <= cycle <= 5` -> `standard`)
    4. Active Section 4 of `task_file` explicit `CYCLE_MODE: WIRING|STANDARD|PROVING`
    5. Latest end-of-tranche audit log (`Closing Wiring` verdict within the last 10 cycles)
    """
    work_dir = Path(work_dir)
    mode_re = re.compile(r"\bCYCLE_MODE\s*:\s*(WIRING|STANDARD|PROVING)\b", re.IGNORECASE)

    def _norm(val: str) -> str:
        return "wiring" if val.lower() == "wiring" else "standard"

    tactical_p = work_dir / "TACTICAL_STEERING.md"
    if tactical_p.is_file():
        m = mode_re.search(tactical_p.read_text(encoding="utf-8", errors="replace"))
        if m:
            return _norm(m.group(1)), "TACTICAL_STEERING.md"

    steering_p = work_dir / "STEERING_GUIDANCE.md"
    if steering_p.is_file():
        m = mode_re.search(steering_p.read_text(encoding="utf-8", errors="replace"))
        if m:
            return _norm(m.group(1)), "STEERING_GUIDANCE.md"

    if 1 <= cycle <= 5:
        return "standard", "new-project default (cycles 1..5 PROVING)"

    resolved_tf = resolve_task_file(work_dir, task_file)
    if resolved_tf is not None and resolved_tf.is_file():
        try:
            prompt_txt = json.loads(resolved_tf.read_text(encoding="utf-8")).get("prompt", "")
            m_s4 = re.search(r"\n4\.\s+MATHEMATICAL ARSENAL\b", prompt_txt)
            s4_txt = prompt_txt[m_s4.start() :] if m_s4 else prompt_txt
            m = mode_re.search(s4_txt)
            if m:
                return _norm(m.group(1)), "Section 4 synthesis"
        except Exception:
            pass

    logs_dir = work_dir / "archive" / "logs"
    if logs_dir.is_dir():
        audits = sorted(logs_dir.glob("cycle_*_carbon_deep_steering_audit.log"))
        if audits:
            latest_a = audits[-1]
            m_c = re.match(r"cycle_(\d+)_", latest_a.name)
            audit_cycle = int(m_c.group(1)) if m_c else 0
            if audit_cycle > 0 and (cycle <= 0 or (cycle - audit_cycle) <= 10):
                a_txt = latest_a.read_text(encoding="utf-8", errors="replace")
                m_rep = re.search(
                    r"##\s*AUDIT REPORT(.*?)(?:<STEERING_GUIDANCE_UPDATE>|<NO_STEERING_UPDATE_NEEDED|\Z)",
                    a_txt,
                    re.DOTALL,
                )
                rep_txt = m_rep.group(1)[:1200] if m_rep else a_txt[-2000:]
                if re.search(r"Executive\s+Verdict[^\n]*Closing\s+Wiring", rep_txt, re.IGNORECASE):
                    return "wiring", f"Tranche audit (Cycle {audit_cycle}: Closing Wiring)"

    return "standard", "default"


def resolve_cycle_budget(
    cycle_mode: str,
    max_iterations: int = 6,
    repair_attempts: int = 4,
) -> Tuple[int, int]:
    """Computes effective `(iterations, repair_attempts)` budget (elevated for WIRING mode)."""
    if (cycle_mode or "").strip().lower() == "wiring":
        return max(int(max_iterations), 10), max(int(repair_attempts), 6)
    return int(max_iterations), int(repair_attempts)


def cycle_state_file(work_dir: Path, cycle: int) -> Path:
    return Path(work_dir) / "archive" / "logs" / f"cycle_{cycle}.state.json"


def write_cycle_state(work_dir: Path, cycle: int, phase: str, **extra: Any) -> Path:
    """Atomically persists per-cycle execution phase for Smart Resume crash/interrupt recovery."""
    logs_dir = Path(work_dir) / "archive" / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    sf = cycle_state_file(work_dir, cycle)
    payload: Dict[str, Any] = {
        "cycle": cycle,
        "phase": phase,
        "updated_at": datetime.now(timezone.utc).isoformat(),
    }
    payload.update(extra)
    tmp_file = sf.with_suffix(sf.suffix + ".tmp")
    with open(tmp_file, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp_file, sf)
    return sf


def infer_legacy_cycle_phase(
    work_dir: Path,
    cycle: int,
    task_slug: str,
    task_file: Optional[Path] = None,
) -> str:
    """Infers Smart Resume phase for cycles started before `cycle_<k>.state.json` existed."""
    logs_dir = Path(work_dir) / "archive" / "logs"
    cycle_log = logs_dir / f"cycle_{cycle}_{task_slug}_session.log"
    if not cycle_log.is_file():
        return "not_started"

    brief_log = logs_dir / f"cycle_{cycle}_neon_strategic_brief.log"
    legacy_brief_log = logs_dir / f"cycle_{cycle}_carbon_high_strategic_brief.log"
    next_cycle_log = logs_dir / f"cycle_{cycle + 1}_{task_slug}_session.log"
    if brief_log.is_file() or legacy_brief_log.is_file() or next_cycle_log.is_file():
        return "done"

    loop_log = logs_dir / "autonomous_loop_execution.log"
    task_name = task_file.name if task_file is not None else "task.json"
    if loop_log.is_file():
        text = loop_log.read_text(encoding="utf-8", errors="ignore")
        if re.search(rf"HYBRID PROVING LOOP: CYCLE {cycle + 1}/", text):
            return "done"
        if re.search(rf"Completed cycles \d+ to {cycle}\b", text):
            return "done"

        banner_matches = list(re.finditer(rf"HYBRID PROVING LOOP: CYCLE {cycle}/", text))
        if banner_matches:
            slice_text = text[banner_matches[-1].start() :]
            if (
                f"Updated {task_name} with Neon strategic brief." in slice_text
                or f"Updated {task_name} with Carbon strategic brief." in slice_text
                or f"Updated {task_name} with strategic brief." in slice_text
                or "Strategic synthesis returned empty response; retaining current prompt." in slice_text
                or f"SUCCESS! Proof 100% verified by Lean 4 kernel in Cycle {cycle}!" in slice_text
            ):
                return "done"
            if "Aggregator completed successfully." in slice_text:
                return "synthesis"
            if f"Cycle {cycle}: Prover process finished" in slice_text:
                return "aggregation"

    return "prover"


def get_cycle_resume_state(
    work_dir: Path,
    cycle: int,
    task_slug: str,
    task_file: Optional[Path] = None,
) -> Dict[str, Any]:
    sf = cycle_state_file(work_dir, cycle)
    if sf.is_file():
        try:
            data = json.loads(sf.read_text(encoding="utf-8"))
            if isinstance(data, dict) and data.get("phase"):
                return data
        except Exception:
            pass
    return {"cycle": cycle, "phase": infer_legacy_cycle_phase(work_dir, cycle, task_slug, task_file=task_file)}


def find_resume_cycle(
    work_dir: Path,
    task_slug: str,
    task_file: Optional[Path] = None,
) -> Tuple[int, Dict[str, Any]]:
    """Finds the first incomplete/interrupted or unstarted cycle for Smart Resume."""
    cycle = 1
    while True:
        state = get_cycle_resume_state(work_dir, cycle, task_slug, task_file=task_file)
        if state.get("phase") != "done":
            return cycle, state
        cycle += 1


def clear_cycle_artifacts(work_dir: Path, cycle: int, task_slug: str) -> None:
    """Removes per-cycle logs, state, and checkpoints when `--restart-cycle` is used."""
    logs_dir = Path(work_dir) / "archive" / "logs"
    targets = [
        cycle_state_file(work_dir, cycle),
        logs_dir / f"cycle_{cycle}_{task_slug}_session.log",
        logs_dir / f"cycle_{cycle}_{task_slug}_session.ckpt.json",
        logs_dir / f"cycle_{cycle}_neon_strategic_brief.log",
        logs_dir / f"cycle_{cycle}_carbon_high_strategic_brief.log",
    ]
    for path in targets:
        if path.is_file():
            path.unlink()


def _is_pid_alive(pid: Optional[int]) -> bool:
    if not pid or pid <= 0:
        return False
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _read_memory_info() -> Dict[str, Any]:
    """Reads Linux `/proc/meminfo` (graceful fallback on non-Linux)."""
    meminfo = Path("/proc/meminfo")
    if not meminfo.is_file():
        return {
            "ram_total_gb": 0.0,
            "ram_available_gb": 0.0,
            "ram_used_gb": 0.0,
            "ram_used_pct": 0.0,
        }
    vals: Dict[str, int] = {}
    try:
        for line in meminfo.read_text(encoding="utf-8", errors="replace").splitlines():
            parts = line.split(":")
            if len(parts) == 2:
                key = parts[0].strip()
                num_str = parts[1].strip().split()[0]
                if num_str.isdigit():
                    vals[key] = int(num_str)
    except OSError:
        pass
    total_kb = vals.get("MemTotal", 0)
    avail_kb = vals.get("MemAvailable", vals.get("MemFree", 0))
    used_kb = max(0, total_kb - avail_kb)
    total_gb = round(total_kb / (1024 * 1024), 2)
    avail_gb = round(avail_kb / (1024 * 1024), 2)
    used_gb = round(used_kb / (1024 * 1024), 2)
    used_pct = round((used_kb / total_kb) * 100.0, 1) if total_kb > 0 else 0.0
    return {
        "ram_total_gb": total_gb,
        "ram_available_gb": avail_gb,
        "ram_used_gb": used_gb,
        "ram_used_pct": used_pct,
    }


class CampaignManager:
    """Manages self-hostable proving campaigns, subprocesses, and artifacts."""

    def __init__(
        self,
        campaigns_root: Optional[Path] = None,
        examples_root: Optional[Path] = None,
        validator_root: Optional[Path] = None,
        attached_workspaces: Optional[Dict[str, Path]] = None,
    ) -> None:
        self.campaigns_root = Path(campaigns_root or DEFAULT_CAMPAIGNS_ROOT).resolve()
        self.examples_root = Path(examples_root or DEFAULT_EXAMPLES_ROOT).resolve()
        self.validator_root = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
        self.campaigns_root.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()
        self._procs: Dict[str, subprocess.Popen] = {}
        self._log_handles: Dict[str, Any] = {}
        if attached_workspaces:
            for cid, wdir in attached_workspaces.items():
                try:
                    self.attach_workspace(wdir, campaign_id=cid)
                except Exception:
                    pass

    def _attached_registry_path(self) -> Path:
        return self.campaigns_root / ".attached_workspaces.json"

    def _load_attached_registry(self) -> Dict[str, Dict[str, Any]]:
        rp = self._attached_registry_path()
        if not rp.is_file():
            return {}
        try:
            raw = json.loads(rp.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                return {
                    str(k): v
                    for k, v in raw.items()
                    if isinstance(v, dict) and isinstance(v.get("work_dir"), str)
                }
        except Exception:
            pass
        return {}

    def _save_attached_registry(self, reg: Dict[str, Dict[str, Any]]) -> None:
        rp = self._attached_registry_path()
        rp.parent.mkdir(parents=True, exist_ok=True)
        tmp = rp.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(reg, indent=2) + "\n", encoding="utf-8")
        os.replace(tmp, rp)

    def list_attached_workspaces(self) -> Dict[str, Dict[str, Any]]:
        """Returns the map of externally attached workspaces registered with this manager."""
        with self._lock:
            return self._load_attached_registry()

    def attach_workspace(
        self,
        work_dir: Path | str,
        *,
        campaign_id: Optional[str] = None,
        name: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Registers an existing local campaign directory by path without copying or moving files."""
        resolved = Path(work_dir).expanduser().resolve()
        if not resolved.is_dir():
            raise FileNotFoundError(f"Workspace directory not found: {resolved}")

        cid = _sanitize_campaign_id(campaign_id or resolved.name)
        with self._lock:
            reg = self._load_attached_registry()
            existing_managed = self.campaigns_root / cid
            if existing_managed.is_dir() and existing_managed.resolve() != resolved:
                raise ValueError(
                    f"Campaign ID '{cid}' already exists as a managed campaign; pass a distinct campaign_id."
                )
            existing_entry = reg.get(cid)
            if existing_entry is not None and Path(existing_entry["work_dir"]).resolve() != resolved:
                raise ValueError(
                    f"Campaign ID '{cid}' is already attached to '{existing_entry['work_dir']}'."
                )
            reg[cid] = {
                "work_dir": str(resolved),
                "name": (name or "").strip() or resolved.name,
                "attached_at": _utc_now(),
            }
            self._save_attached_registry(reg)
        return self.get_campaign(cid)

    def detach_workspace(self, campaign_id: str) -> Dict[str, Any]:
        """Unregisters an externally attached workspace without modifying or deleting any files."""
        cid = _validate_existing_id(campaign_id)
        with self._lock:
            reg = self._load_attached_registry()
            removed = reg.pop(cid, None)
            if removed is None:
                raise FileNotFoundError(f"Attached workspace not found: {cid}")
            self._save_attached_registry(reg)
        return {"detached": True, "campaign_id": cid, "work_dir": removed.get("work_dir")}

    def _is_attached(self, campaign_id: str) -> bool:
        return campaign_id in self._load_attached_registry()

    def _campaign_dir(self, campaign_id: str) -> Path:
        cid = _validate_existing_id(campaign_id)
        reg = self._load_attached_registry()
        if cid in reg:
            return Path(reg[cid]["work_dir"]).resolve()
        return self.campaigns_root / cid

    def _load_or_infer_config(self, work_dir: Path, campaign_id: str) -> CampaignConfig:
        """Loads `campaign.json`/`.yaml` if present, or infers a non-destructive config for legacy workspaces."""
        cfg_path = self._config_path(work_dir)
        if cfg_path.is_file():
            return CampaignConfig.load(cfg_path)

        reg_entry = self._load_attached_registry().get(campaign_id) or {}
        inferred_name = str(reg_entry.get("name") or work_dir.name)
        inferred_desc = ""
        task_file = resolve_task_file(work_dir)
        if task_file is not None and task_file.is_file():
            try:
                tdata = json.loads(task_file.read_text(encoding="utf-8"))
                inferred_name = str(tdata.get("task_id") or inferred_name)
                inferred_desc = str(tdata.get("description") or "")[:300]
            except Exception:
                pass
        enable_audit = (work_dir / "ENABLE_CARBON_TRANCHE_AUDIT").is_file()
        return CampaignConfig(
            campaign_id=campaign_id,
            name=inferred_name,
            description=inferred_desc,
            supervisor=SupervisorPolicy(enable_tranche_audit=enable_audit),
            validator_root=str(self.validator_root),
        )

    def _config_path(self, work_dir: Path) -> Path:
        for name in ("campaign.json", "campaign.yaml", "campaign.yml"):
            p = work_dir / name
            if p.is_file():
                return p
        return work_dir / "campaign.json"

    def _state_path(self, work_dir: Path) -> Path:
        return work_dir / "campaign_state.json"

    def _log_path(self, work_dir: Path) -> Path:
        return work_dir / "archive" / "logs" / "autonomous_loop_execution.log"

    def _load_state(self, work_dir: Path) -> Dict[str, Any]:
        sp = self._state_path(work_dir)
        if sp.is_file():
            try:
                data = json.loads(sp.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    return data
            except Exception:
                pass
        return {
            "status": "idle",
            "cycle": 0,
            "phase": "not_started",
            "pid": None,
            "started_at": None,
            "updated_at": _utc_now(),
        }

    def _save_state(self, work_dir: Path, state: Dict[str, Any]) -> None:
        state["updated_at"] = _utc_now()
        sp = self._state_path(work_dir)
        sp.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")

    def _append_log(self, work_dir: Path, message: str) -> None:
        lp = self._log_path(work_dir)
        lp.parent.mkdir(parents=True, exist_ok=True)
        ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        with open(lp, "a", encoding="utf-8") as f:
            f.write(f"[{ts}] {message}\n")

    def _is_running(self, campaign_id: str, state: Dict[str, Any]) -> Tuple[bool, Optional[int]]:
        with self._lock:
            proc = self._procs.get(campaign_id)
            if proc is not None:
                rc = proc.poll()
                if rc is None:
                    return True, proc.pid
                # Subprocess exited: clean up handle
                self._procs.pop(campaign_id, None)
                fh = self._log_handles.pop(campaign_id, None)
                if fh is not None:
                    try:
                        fh.close()
                    except Exception:
                        pass
                return False, None
        pid = state.get("pid")
        if isinstance(pid, int) and state.get("status") == "running" and _is_pid_alive(pid):
            return True, pid
        return False, None

    def create_campaign(
        self,
        *,
        name: str,
        challenge_lean: str,
        campaign_id: Optional[str] = None,
        description: str = "",
        test_lemmas_lean: Optional[str] = None,
        steering_guidance: Optional[str] = None,
        config_overrides: Optional[Dict[str, Any]] = None,
        overwrite: bool = False,
    ) -> Dict[str, Any]:
        """Creates a new runnable campaign workspace."""
        cid = _sanitize_campaign_id(campaign_id or name)
        work_dir = self.campaigns_root / cid
        if work_dir.exists() and not overwrite:
            # Make unique suffix if not overwriting
            suffix = int(time.time()) % 10000
            cid = _sanitize_campaign_id(f"{cid}_{suffix}")
            work_dir = self.campaigns_root / cid

        work_dir.mkdir(parents=True, exist_ok=True)
        (work_dir / "archive" / "logs").mkdir(parents=True, exist_ok=True)

        cfg_data: Dict[str, Any] = dict(config_overrides or {})
        cfg_data["campaign_id"] = cid
        cfg_data["name"] = name or cid
        if description:
            cfg_data["description"] = description
        cfg = CampaignConfig.from_dict(cfg_data)
        cfg.save(work_dir / "campaign.json")

        sync_task_bundle(work_dir, cid, challenge_lean)

        if test_lemmas_lean is not None and test_lemmas_lean.strip():
            (work_dir / "TestLemmas.lean").write_text(test_lemmas_lean, encoding="utf-8")

        steering_text = (
            steering_guidance
            if steering_guidance is not None
            else f"# Steering Guidance — {cfg.name}\n\n## Active Targets\n- Prioritize closing targets in `Challenge.lean`.\n"
        )
        (work_dir / "STEERING_GUIDANCE.md").write_text(steering_text, encoding="utf-8")

        lib_path = work_dir / "Verified_Library.lean"
        if not lib_path.is_file():
            lib_path.write_text(
                "import Mathlib\n\n"
                f"/-! Verified lemma library for campaign `{cid}`. -/\n",
                encoding="utf-8",
            )

        self._save_state(
            work_dir,
            {
                "status": "idle",
                "cycle": 0,
                "max_cycles": cfg.supervisor.cycles,
                "phase": "ready",
                "pid": None,
                "started_at": None,
                "last_preflight": None,
                "last_treeshake": None,
                "pause_after_cycle": bool(cfg.supervisor.pause_after_cycle),
                "awaiting_human_approval": False,
                "proposed_steering": "",
                "resume_from_cycle": 1,
                "last_dry_run": False,
            },
        )
        self._append_log(work_dir, f"Campaign '{cid}' initialized (backend_mode={cfg.backend_mode}, tier={cfg.supervisor.tier}).")
        return self.get_campaign(cid)

    def create_from_example(
        self,
        example_name: str = "number_theory_demo",
        *,
        campaign_id: Optional[str] = None,
        config_overrides: Optional[Dict[str, Any]] = None,
    ) -> Dict[str, Any]:
        """1-click clones a public example (default `number_theory_demo`) into a runnable campaign."""
        safe_example = _validate_existing_id(example_name)
        ex_dir = self.examples_root / safe_example
        if not ex_dir.is_dir():
            raise FileNotFoundError(f"Example not found: {ex_dir}")

        challenge_file = ex_dir / "Challenge.lean"
        if not challenge_file.is_file():
            raise FileNotFoundError(f"Example missing Challenge.lean: {challenge_file}")

        challenge_src = challenge_file.read_text(encoding="utf-8")
        test_lemmas_file = ex_dir / "TestLemmas.lean"
        test_lemmas_src = test_lemmas_file.read_text(encoding="utf-8") if test_lemmas_file.is_file() else None
        steering_file = ex_dir / "STEERING_GUIDANCE.md"
        steering_src = steering_file.read_text(encoding="utf-8") if steering_file.is_file() else None

        base_cfg: Dict[str, Any] = {}
        cfg_file = ex_dir / "campaign.json"
        if cfg_file.is_file():
            base_cfg = json.loads(cfg_file.read_text(encoding="utf-8"))

        if config_overrides:
            for k, v in config_overrides.items():
                if isinstance(v, dict) and isinstance(base_cfg.get(k), dict):
                    merged = dict(base_cfg[k])
                    merged.update(v)
                    base_cfg[k] = merged
                else:
                    base_cfg[k] = v

        target_id = campaign_id or f"{safe_example}_{int(time.time()) % 10000}"
        return self.create_campaign(
            name=str(base_cfg.get("name") or safe_example),
            campaign_id=target_id,
            description=str(base_cfg.get("description") or ""),
            challenge_lean=challenge_src,
            test_lemmas_lean=test_lemmas_src,
            steering_guidance=steering_src,
            config_overrides=base_cfg,
            overwrite=False,
        )

    def get_campaign(self, campaign_id: str) -> Dict[str, Any]:
        """Returns full metadata, config, live metrics, and milestone progress for a single campaign."""
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        cfg = self._load_or_infer_config(work_dir, campaign_id)
        state = self._load_state(work_dir)
        running, pid = self._is_running(campaign_id, state)
        if not running and state.get("status") == "running":
            state["status"] = "completed" if state.get("phase") == "done" else "stopped"
            state["pid"] = None
            self._save_state(work_dir, state)

        # For attached/legacy workspaces without campaign_state.json, infer latest cycle from logs
        inferred_cycle = int(state.get("cycle", 0))
        inferred_phase = str(state.get("phase", "ready"))
        if inferred_cycle == 0 and not self._state_path(work_dir).is_file():
            logs_dir = work_dir / "archive" / "logs"
            latest_c = detect_latest_cycle(logs_dir)
            if latest_c > 0:
                inferred_cycle = latest_c
                cstate = cycle_state_file(work_dir, latest_c)
                if cstate.is_file():
                    try:
                        inferred_phase = str(
                            json.loads(cstate.read_text(encoding="utf-8")).get("phase") or inferred_phase
                        )
                    except Exception:
                        pass

        metrics = parse_library_metrics(work_dir)
        milestones = compute_milestone_progress(work_dir, problem_label=cfg.name)
        task_file = resolve_task_file(work_dir)
        cycle_mode, cycle_mode_source = detect_cycle_mode(work_dir, cycle=inferred_cycle, task_file=task_file)

        return {
            "campaign_id": campaign_id,
            "name": cfg.name,
            "description": cfg.description,
            "work_dir": str(work_dir),
            "attached": self._is_attached(campaign_id),
            "task_file": str(task_file) if task_file is not None else None,
            "running": running,
            "pid": pid,
            "status": "running" if running else state.get("status", "idle"),
            "cycle": inferred_cycle,
            "max_cycles": int(state.get("max_cycles", cfg.supervisor.cycles)),
            "phase": inferred_phase,
            "cycle_mode": cycle_mode,
            "cycle_mode_source": cycle_mode_source,
            "started_at": state.get("started_at"),
            "updated_at": state.get("updated_at"),
            "last_preflight": state.get("last_preflight"),
            "last_treeshake": state.get("last_treeshake"),
            "pause_after_cycle": bool(state.get("pause_after_cycle", cfg.supervisor.pause_after_cycle)),
            "awaiting_human_approval": bool(state.get("awaiting_human_approval", False)),
            "proposed_steering": str(state.get("proposed_steering") or ""),
            "resume_from_cycle": int(state.get("resume_from_cycle", 1)),
            "metrics": metrics,
            "milestones": milestones,
            "config": cfg.to_dict(),
            "has_test_lemmas": (work_dir / "TestLemmas.lean").is_file(),
        }

    def list_campaigns(self) -> List[Dict[str, Any]]:
        """Lists all managed campaigns under `campaigns_root` plus all attached external workspaces."""
        items: List[Dict[str, Any]] = []
        seen_ids: set[str] = set()
        if self.campaigns_root.is_dir():
            for entry in sorted(self.campaigns_root.iterdir()):
                if not entry.is_dir():
                    continue
                if not _SAFE_ID_RE.match(entry.name):
                    continue
                if not (entry / "campaign.json").is_file() and not (entry / "Challenge.lean").is_file():
                    continue
                try:
                    items.append(self.get_campaign(entry.name))
                    seen_ids.add(entry.name)
                except Exception:
                    continue

        for cid, meta in sorted(self._load_attached_registry().items()):
            if cid in seen_ids:
                continue
            wdir = Path(meta.get("work_dir", ""))
            if not wdir.is_dir():
                continue
            try:
                items.append(self.get_campaign(cid))
                seen_ids.add(cid)
            except Exception:
                continue
        return items

    def start_campaign(
        self,
        campaign_id: str,
        *,
        dry_run: bool = False,
        byok_tier_config: Optional[Dict[str, Dict[str, str]]] = None,
        enforce_byok: bool = False,
        is_admin: bool = False,
        max_active_campaigns: int = 1,
        max_rss_cap_gb: float = 16.0,
    ) -> Dict[str, Any]:
        """Launches the campaign runner as a managed background subprocess."""
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        cfg = self._load_or_infer_config(work_dir, campaign_id)
        state = self._load_state(work_dir)
        running, pid = self._is_running(campaign_id, state)
        if running:
            return {
                "started": False,
                "already_running": True,
                "campaign_id": campaign_id,
                "pid": pid,
                "campaign": self.get_campaign(campaign_id),
            }

        # Host safety guardrail: max 1 active campaign per non-admin user
        if enforce_byok and not is_admin:
            active_other = sum(
                1
                for c in self.list_campaigns()
                if c.get("running") and c.get("campaign_id") != campaign_id
            )
            if active_other >= max_active_campaigns:
                raise ConcurrencyLimitError(
                    f"Host safety guardrail: max {max_active_campaigns} active campaign allowed per user."
                )

        # Host safety guardrail: cap max_rss_gb <= 16.0
        effective_rss_gb = float(cfg.supervisor.max_rss_gb)
        if enforce_byok:
            effective_rss_gb = min(effective_rss_gb, float(max_rss_cap_gb))

        # BYOK enforcement: require user's prover API key unless dry_run or mock
        is_dry_or_mock = bool(dry_run or cfg.backend_mode == "mock")
        if enforce_byok and not is_dry_or_mock:
            prover_byok = (byok_tier_config or {}).get("prover") or {}
            if not str(prover_byok.get("api_key") or "").strip():
                raise ValueError(
                    f"Missing required BYOK API key for tier '{cfg.supervisor.tier}' (prover). "
                    "Add your key in BYOK Settings or run with dry_run=true."
                )

        lp = self._log_path(work_dir)
        lp.parent.mkdir(parents=True, exist_ok=True)

        env = dict(os.environ)
        if enforce_byok:
            # NEVER fall back to host's personal .env LLM API keys!
            for k in _HOST_KEY_ENV_VARS:
                env.pop(k, None)
            for ep in (cfg.prover, cfg.synthesizer, cfg.auditor):
                if ep.api_key_env:
                    env.pop(ep.api_key_env, None)

            # Inject ONLY the user's BYOK keys & tier endpoint presets
            if byok_tier_config:
                role_map = (
                    ("prover", cfg.prover, "PROVER"),
                    ("synthesizer", cfg.synthesizer, "SYNTHESIZER"),
                    ("auditor", cfg.auditor, "AUDITOR"),
                )
                for role_name, ep_cfg, env_prefix in role_map:
                    rc = byok_tier_config.get(role_name) or {}
                    key_val = str(rc.get("api_key") or "").strip()
                    if key_val and ep_cfg.api_key_env:
                        env[ep_cfg.api_key_env] = key_val
                    base_url_val = str(rc.get("base_url") or "").strip()
                    model_val = str(rc.get("model") or "").strip()
                    if base_url_val:
                        env[f"PROOF_HARNESS_{env_prefix}_BASE_URL"] = base_url_val
                    if model_val:
                        env[f"PROOF_HARNESS_{env_prefix}_MODEL"] = model_val

        env["PYTHONUNBUFFERED"] = "1"
        env["PROVER_MAX_RSS_GB"] = str(effective_rss_gb)
        env["ENABLE_DIVERSITY_BRANCHING"] = "1" if cfg.supervisor.enable_diversity_branching else "0"
        env["ENABLE_AUTO_TREESHAKE"] = "1" if cfg.supervisor.enable_auto_treeshake else "0"
        env["ENABLE_TRANCHE_AUDIT"] = "1" if cfg.supervisor.enable_tranche_audit else "0"
        env["ENABLE_SUBGOAL_CACHE"] = "1" if cfg.supervisor.enable_subgoal_cache else "0"
        env["ENABLE_EVOLVE_VALUE"] = "1" if cfg.supervisor.enable_evolve_value else "0"
        env["ENABLE_PALOMAR_SEARCH"] = "1" if cfg.supervisor.enable_palomar_search else "0"
        env["PROOF_HARNESS_STALL_THRESHOLD"] = str(cfg.supervisor.stall_threshold)
        env["PROOF_HARNESS_WORK_DIR"] = str(work_dir)
        env["PROOF_HARNESS_CAMPAIGN_ID"] = campaign_id

        if cfg.backend_mode == "custom" and cfg.custom_command and not dry_run:
            cmd = list(cfg.custom_command)
        else:
            cmd = [
                sys.executable,
                "-m",
                "core_engine.campaign_runner",
                "--work-dir",
                str(work_dir),
            ]
            if is_dry_or_mock:
                cmd.append("--dry-run")
            elif not self._config_path(work_dir).is_file():
                tf = resolve_task_file(work_dir)
                if tf is not None:
                    cmd.extend(["--task-file", str(tf)])

        # Reset resume_from_cycle to 1 if starting a fresh/completed/idle campaign
        if state.get("status") not in ("paused",):
            state["resume_from_cycle"] = 1
        state.update(
            {
                "status": "running",
                "phase": "starting",
                "started_at": state.get("started_at") or _utc_now(),
                "max_cycles": cfg.supervisor.cycles,
                "awaiting_human_approval": False,
                "last_dry_run": bool(dry_run),
            }
        )
        self._save_state(work_dir, state)

        with self._lock:
            log_fh = open(lp, "a", encoding="utf-8")
            proc = subprocess.Popen(
                cmd,
                cwd=str(PROJECT_ROOT),
                env=env,
                stdout=log_fh,
                stderr=subprocess.STDOUT,
                start_new_session=True,
            )
            self._procs[campaign_id] = proc
            self._log_handles[campaign_id] = log_fh

        state["pid"] = proc.pid
        self._save_state(work_dir, state)
        return {
            "started": True,
            "already_running": False,
            "campaign_id": campaign_id,
            "pid": proc.pid,
            "command": cmd,
            "campaign": self.get_campaign(campaign_id),
        }

    def stop_campaign(self, campaign_id: str, timeout: float = 5.0) -> Dict[str, Any]:
        """Stops a running campaign subprocess cleanly."""
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        state = self._load_state(work_dir)
        stopped = False

        with self._lock:
            proc = self._procs.pop(campaign_id, None)
            fh = self._log_handles.pop(campaign_id, None)

        if proc is not None:
            if proc.poll() is None:
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except Exception:
                    proc.terminate()
                try:
                    proc.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except Exception:
                        proc.kill()
                    proc.wait(timeout=2.0)
                stopped = True
            if fh is not None:
                try:
                    fh.close()
                except Exception:
                    pass
        else:
            pid = state.get("pid")
            if isinstance(pid, int) and _is_pid_alive(pid):
                try:
                    os.kill(pid, signal.SIGTERM)
                    stopped = True
                except OSError:
                    pass

        state["status"] = "stopped"
        state["pid"] = None
        state["phase"] = "stopped"
        self._save_state(work_dir, state)
        self._append_log(work_dir, f"Campaign '{campaign_id}' stopped by operator.")
        return {
            "stopped": stopped,
            "campaign_id": campaign_id,
            "campaign": self.get_campaign(campaign_id),
        }

    def run_preflight(
        self,
        campaign_id: str,
        *,
        skip_lean: bool = False,
        timeout: float = 180.0,
        campaign_mode: str = "auto",
        runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
    ) -> Dict[str, Any]:
        """Runs `scripts/preflight_challenge.py` on the campaign workspace."""
        from scripts.preflight_challenge import run_preflight as _run_preflight

        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        cfg = self._load_or_infer_config(work_dir, campaign_id)
        # Ensure task_bundle is synced before preflight
        ch_file = work_dir / "Challenge.lean"
        if ch_file.is_file() and not (work_dir / "task_bundle" / "manifest.json").is_file():
            sync_task_bundle(work_dir, campaign_id, ch_file.read_text(encoding="utf-8"))

        val_root = cfg.resolved_validator_root()
        if not val_root.is_dir() and self.validator_root.is_dir():
            val_root = self.validator_root

        result = _run_preflight(
            work_dir=work_dir,
            validator_root=val_root,
            timeout=timeout,
            skip_lean=skip_lean,
            campaign_mode=campaign_mode,
            runner=runner,
        )
        state = self._load_state(work_dir)
        state["last_preflight"] = {
            "ok": result["ok"],
            "timestamp": _utc_now(),
            "checks": result["checks"],
            "errors": result["errors"],
        }
        self._save_state(work_dir, state)
        self._append_log(
            work_dir,
            f"[Preflight] ok={result['ok']} checks={len(result['checks'])} errors={len(result['errors'])}",
        )
        return result

    def run_treeshake(
        self,
        campaign_id: str,
        *,
        min_pruned_lines: int = 0,
        verify_lean: bool = True,
        recent_cycles: int = DEFAULT_RECENT_CYCLES,
        lean_runner: Optional[Callable[..., subprocess.CompletedProcess]] = None,
    ) -> Dict[str, Any]:
        """Triggers fail-safe `core_engine/tree_shaker.py` on `Verified_Library.lean`."""
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        cfg = self._load_or_infer_config(work_dir, campaign_id)
        state = self._load_state(work_dir)
        val_root = cfg.resolved_validator_root()
        if not val_root.is_dir() and self.validator_root.is_dir():
            val_root = self.validator_root

        res: TreeShakeResult = tree_shake_library(
            work_dir=work_dir,
            cycle=int(state.get("cycle", 0)),
            recent_cycles=recent_cycles,
            min_pruned_lines=min_pruned_lines,
            verify_lean=verify_lean,
            validator_root=val_root,
            lean_runner=lean_runner,
        )
        payload = {
            "replaced": res.replaced,
            "reason": res.reason,
            "original_lines": res.original_lines,
            "new_lines": res.new_lines,
            "pruned_lines": res.pruned_lines,
            "original_decls": res.original_decls,
            "kept_decls": res.kept_decls,
            "pruned_decls": res.pruned_decls,
            "root_count": res.root_count,
            "lean_verified": res.lean_verified,
            "pruned_names": res.pruned_names,
            "backup_path": str(res.backup_path) if res.backup_path else None,
            "parked_path": str(res.parked_path) if res.parked_path else None,
            "timestamp": _utc_now(),
        }
        state["last_treeshake"] = payload
        self._save_state(work_dir, state)
        self._append_log(
            work_dir,
            f"[TreeShake] replaced={res.replaced} pruned_decls={res.pruned_decls} "
            f"pruned_lines={res.pruned_lines} reason={res.reason}",
        )
        return payload

    def _steering_backups_dir(self, work_dir: Path) -> Path:
        return work_dir / "archive" / "steering_backups"

    def _backup_steering(self, work_dir: Path, reason: str = "edit") -> Optional[str]:
        p = work_dir / "STEERING_GUIDANCE.md"
        if not p.is_file():
            return None
        existing = p.read_text(encoding="utf-8", errors="replace")
        bdir = self._steering_backups_dir(work_dir)
        bdir.mkdir(parents=True, exist_ok=True)
        ts = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S_%fZ")
        safe_reason = re.sub(r"[^A-Za-z0-9_-]+", "_", reason).strip("_") or "edit"
        backup_name = f"steering_{ts}_{safe_reason}.md"
        (bdir / backup_name).write_text(existing, encoding="utf-8")
        return backup_name

    def read_steering(self, campaign_id: str) -> str:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        p = work_dir / "STEERING_GUIDANCE.md"
        if not p.is_file():
            return ""
        return p.read_text(encoding="utf-8", errors="replace")

    def write_steering(self, campaign_id: str, content: str, *, reason: str = "edit") -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        backup_id = self._backup_steering(work_dir, reason=reason)
        p = work_dir / "STEERING_GUIDANCE.md"
        p.write_text(content, encoding="utf-8")
        self._append_log(
            work_dir,
            f"[Steering] STEERING_GUIDANCE.md updated ({len(content)} chars, backup={backup_id}).",
        )
        return {
            "campaign_id": campaign_id,
            "path": str(p),
            "length": len(content),
            "backup_id": backup_id,
            "updated_at": _utc_now(),
        }

    def list_steering_history(self, campaign_id: str, limit: int = 50) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        bdir = self._steering_backups_dir(work_dir)
        backups: List[Dict[str, Any]] = []
        if bdir.is_dir():
            files = sorted(
                (f for f in bdir.iterdir() if f.is_file() and _SAFE_BACKUP_RE.match(f.name)),
                key=lambda x: x.name,
                reverse=True,
            )[: max(1, int(limit))]
            for f in files:
                text = f.read_text(encoding="utf-8", errors="replace")
                stat = f.stat()
                preview_lines = [ln.strip() for ln in text.splitlines() if ln.strip()][:2]
                backups.append(
                    {
                        "backup_id": f.name,
                        "created_at": datetime.fromtimestamp(stat.st_mtime, tz=timezone.utc).strftime(
                            "%Y-%m-%dT%H:%M:%SZ"
                        ),
                        "size": len(text),
                        "preview": " | ".join(preview_lines)[:180],
                    }
                )
        return {
            "campaign_id": campaign_id,
            "count": len(backups),
            "backups": backups,
        }

    def rollback_steering(self, campaign_id: str, backup_id: str) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        if not backup_id or not _SAFE_BACKUP_RE.match(backup_id):
            raise ValueError(f"Invalid backup_id: {backup_id!r}")
        bpath = self._steering_backups_dir(work_dir) / backup_id
        if not bpath.is_file():
            raise FileNotFoundError(f"Steering backup not found: {backup_id}")

        restored_content = bpath.read_text(encoding="utf-8", errors="replace")
        pre_rollback_backup = self._backup_steering(work_dir, reason="pre_rollback")
        p = work_dir / "STEERING_GUIDANCE.md"
        p.write_text(restored_content, encoding="utf-8")
        self._append_log(
            work_dir,
            f"[Steering] Rolled back STEERING_GUIDANCE.md to {backup_id} (prior saved as {pre_rollback_backup}).",
        )
        return {
            "campaign_id": campaign_id,
            "restored_from": backup_id,
            "pre_rollback_backup": pre_rollback_backup,
            "content": restored_content,
            "length": len(restored_content),
            "updated_at": _utc_now(),
        }

    def append_steering_directive(
        self,
        campaign_id: str,
        directive: str,
        *,
        author: str = "",
        label: str = "Human-Expert Directive",
    ) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        clean_dir = (directive or "").strip()
        if not clean_dir:
            raise ValueError("Directive text cannot be empty.")

        current = self.read_steering(campaign_id)
        ts = _utc_now()
        who = f" ({author})" if author else ""
        block = f"\n\n### [{label} — {ts}]{who}\n{clean_dir}\n"
        updated = current.rstrip() + block if current.strip() else block.lstrip()
        res = self.write_steering(campaign_id, updated, reason="directive")
        res["content"] = updated
        return res

    def set_checkpoint(self, campaign_id: str, pause_after_cycle: bool) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        state = self._load_state(work_dir)
        state["pause_after_cycle"] = bool(pause_after_cycle)
        self._save_state(work_dir, state)
        self._append_log(
            work_dir,
            f"[Checkpoint] pause_after_cycle set to {bool(pause_after_cycle)}.",
        )
        return {
            "campaign_id": campaign_id,
            "pause_after_cycle": bool(pause_after_cycle),
            "awaiting_human_approval": bool(state.get("awaiting_human_approval", False)),
            "status": state.get("status", "idle"),
            "phase": state.get("phase", "ready"),
        }

    def approve_steering(
        self,
        campaign_id: str,
        *,
        approved_steering: Optional[str] = None,
        resume: bool = True,
        pause_after_cycle: Optional[bool] = None,
        byok_tier_config: Optional[Dict[str, Dict[str, str]]] = None,
        enforce_byok: bool = False,
        is_admin: bool = False,
    ) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        state = self._load_state(work_dir)

        backup_id: Optional[str] = None
        if approved_steering is not None:
            wres = self.write_steering(campaign_id, approved_steering, reason="human_approval")
            backup_id = wres.get("backup_id")

        state["awaiting_human_approval"] = False
        state["proposed_steering"] = ""
        if pause_after_cycle is not None:
            state["pause_after_cycle"] = bool(pause_after_cycle)
        self._save_state(work_dir, state)
        self._append_log(
            work_dir,
            f"[Checkpoint] Human-expert steering approved (resume={resume}, pause_after_cycle={state.get('pause_after_cycle')}).",
        )

        resumed = False
        start_result: Optional[Dict[str, Any]] = None
        if resume:
            cfg = self._load_or_infer_config(work_dir, campaign_id)
            resume_cycle = int(state.get("resume_from_cycle", 1))
            if resume_cycle <= cfg.supervisor.cycles:
                start_result = self.start_campaign(
                    campaign_id,
                    dry_run=bool(state.get("last_dry_run", False)),
                    byok_tier_config=byok_tier_config,
                    enforce_byok=enforce_byok,
                    is_admin=is_admin,
                )
                resumed = bool(start_result.get("started"))
            else:
                state["status"] = "completed"
                state["phase"] = "done"
                self._save_state(work_dir, state)

        return {
            "campaign_id": campaign_id,
            "approved": True,
            "resumed": resumed,
            "backup_id": backup_id,
            "campaign": self.get_campaign(campaign_id),
        }

    def search_library_signatures(
        self,
        campaign_id: str,
        query: str = "",
        limit: int = 50,
    ) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        lib_path = work_dir / "Verified_Library.lean"
        if not lib_path.is_file():
            return {
                "campaign_id": campaign_id,
                "query": query,
                "total_matches": 0,
                "results": [],
            }

        lines = lib_path.read_text(encoding="utf-8", errors="replace").splitlines()
        q = (query or "").strip().lower()
        matches: List[Dict[str, Any]] = []
        n_lines = len(lines)
        for idx, line in enumerate(lines):
            m = _LEAN_DECL_SIG_RE.match(line.strip())
            if not m:
                continue
            kind, name = m.group(1), m.group(2)
            # Collect signature lines up to `:=` or `where` (max 6 lines)
            sig_parts: List[str] = []
            for j in range(idx, min(idx + 6, n_lines)):
                seg = lines[j].rstrip()
                if ":=" in seg:
                    sig_parts.append(seg.split(":=", 1)[0].rstrip())
                    break
                if j > idx and seg.strip().startswith("where"):
                    break
                sig_parts.append(seg)
            signature = " ".join(s.strip() for s in sig_parts if s.strip())
            if not q or q in name.lower() or q in signature.lower() or q in kind.lower():
                matches.append(
                    {
                        "kind": kind,
                        "name": name,
                        "line": idx + 1,
                        "signature": signature,
                    }
                )

        capped = matches[: max(1, min(int(limit), 200))]
        return {
            "campaign_id": campaign_id,
            "query": query,
            "total_matches": len(matches),
            "results": capped,
        }

    def read_logs(self, campaign_id: str, tail: int = 200) -> Dict[str, Any]:
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")
        lp = self._log_path(work_dir)
        lines: List[str] = []
        if lp.is_file():
            all_lines = lp.read_text(encoding="utf-8", errors="replace").splitlines()
            total = len(all_lines)
            lines = all_lines[-max(1, int(tail)):] if tail > 0 else all_lines
        else:
            total = 0

        synth_path = work_dir / "STRATEGIC_SYNTHESIS.md"
        synthesis = synth_path.read_text(encoding="utf-8", errors="replace") if synth_path.is_file() else ""
        return {
            "campaign_id": campaign_id,
            "log_path": str(lp),
            "total_lines": total,
            "lines": lines,
            "synthesis": synthesis,
        }

    def get_system_health(self) -> Dict[str, Any]:
        mem = _read_memory_info()
        lake_bin = self.validator_root / ".elan" / "bin" / "lake"
        campaigns = self.list_campaigns()
        active_count = sum(1 for c in campaigns if c.get("running"))
        return {
            "status": "ok",
            "timestamp": _utc_now(),
            **mem,
            "validator_root": str(self.validator_root),
            "validator_present": lake_bin.is_file(),
            "active_campaigns": active_count,
            "total_campaigns": len(campaigns),
            "campaigns_root": str(self.campaigns_root),
        }


# ---------------------------------------------------------------------------
# Self-Contained Autonomous Campaign Loop (CLI Entrypoint)
# ---------------------------------------------------------------------------


def _call_chat_completion(
    endpoint: EndpointConfig,
    system_prompt: str,
    user_prompt: str,
) -> Optional[str]:
    """Minimal OpenAI-compatible chat completion helper with graceful offline fallback."""
    api_key = endpoint.resolve_api_key()
    base = endpoint.base_url.rstrip("/")
    url = base if base.endswith("/chat/completions") else f"{base}/chat/completions"

    headers = {"Content-Type": "application/json"}
    if api_key:
        headers["Authorization"] = f"Bearer {api_key}"

    payload = json.dumps(
        {
            "model": endpoint.model,
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_prompt},
            ],
            "temperature": 0.2,
        }
    ).encode("utf-8")

    req = urllib.request.Request(url, data=payload, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=min(endpoint.timeout_seconds, 120.0)) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            choices = body.get("choices") or []
            if choices:
                return str(choices[0].get("message", {}).get("content", "")).strip()
    except (urllib.error.URLError, TimeoutError, OSError, ValueError, KeyError):
        return None
    return None


def _apply_env_endpoint_overrides(cfg: CampaignConfig) -> None:
    """Applies per-tier BYOK endpoint base_url/model overrides from subprocess env if present."""
    for ep, prefix in (
        (cfg.prover, "PROVER"),
        (cfg.synthesizer, "SYNTHESIZER"),
        (cfg.auditor, "AUDITOR"),
    ):
        bu = os.environ.get(f"PROOF_HARNESS_{prefix}_BASE_URL", "").strip()
        md = os.environ.get(f"PROOF_HARNESS_{prefix}_MODEL", "").strip()
        if bu:
            ep.base_url = bu
        if md:
            ep.model = md


def _read_state_json(state_path: Path) -> Dict[str, Any]:
    if state_path.is_file():
        try:
            data = json.loads(state_path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return data
        except Exception:
            pass
    return {}


def _run_mock_loop(work_dir: Path, cfg: CampaignConfig) -> int:
    """Deterministic dry-run loop for fast automated testing & UI demos."""
    state_path = work_dir / "campaign_state.json"
    synth_path = work_dir / "STRATEGIC_SYNTHESIS.md"
    lib_path = work_dir / "Verified_Library.lean"

    def _log(msg: str) -> None:
        ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        print(f"[{ts}] {msg}", flush=True)

    def _write_state(status: str, cycle: int, phase: str, **extra: Any) -> None:
        cur = _read_state_json(state_path)
        cur.update(
            {
                "status": status,
                "cycle": cycle,
                "max_cycles": cfg.supervisor.cycles,
                "phase": phase,
                "pid": os.getpid() if status == "running" else None,
                "updated_at": _utc_now(),
            }
        )
        cur.update(extra)
        state_path.write_text(json.dumps(cur, indent=2) + "\n", encoding="utf-8")

    initial_state = _read_state_json(state_path)
    start_cycle = max(1, int(initial_state.get("resume_from_cycle", 1)))

    _log(
        f"[MockRunner] Starting dry-run campaign '{cfg.campaign_id}' "
        f"(tier={cfg.supervisor.tier}, start_cycle={start_cycle}, cycles={cfg.supervisor.cycles})"
    )
    for c in range(start_cycle, cfg.supervisor.cycles + 1):
        _write_state("running", c, "proving", awaiting_human_approval=False)
        _log(f"[Cycle {c}/{cfg.supervisor.cycles}] Prover ({cfg.prover.model}) exploring subgoals...")
        time.sleep(0.05)
        if c == 1 and lib_path.is_file():
            existing = lib_path.read_text(encoding="utf-8", errors="replace")
            if "lemma c1_mock_helper" not in existing:
                lib_path.write_text(
                    existing.rstrip()
                    + "\n\nlemma c1_mock_helper : 1 + 1 = 2 := by rfl\n",
                    encoding="utf-8",
                )
            _log("[Cycle 1] Verified 1 helper lemma (`c1_mock_helper`) in Verified_Library.lean.")
        if c == cfg.supervisor.stall_threshold and cfg.supervisor.enable_diversity_branching:
            _log(
                f"[Cycle {c}] Stall threshold ({cfg.supervisor.stall_threshold}) reached — "
                "diversity brancher generated 3 orthogonal proof sketches."
            )
        _write_state("running", c, "synthesis")
        synth_path.write_text(
            f"# Strategic Synthesis — {cfg.name}\n\n"
            f"- **Cycle:** {c} / {cfg.supervisor.cycles}\n"
            f"- **Tier:** `{cfg.supervisor.tier}`\n"
            f"- **Prover:** `{cfg.prover.model}` @ `{cfg.prover.base_url}`\n"
            f"- **Synthesizer:** `{cfg.synthesizer.model}`\n"
            f"- **Auditor:** `{cfg.auditor.model}`\n"
            f"- **Nexus Upgrades:** subgoal_cache={cfg.supervisor.enable_subgoal_cache}, "
            f"diversity_branching={cfg.supervisor.enable_diversity_branching}, "
            f"evolve_value={cfg.supervisor.enable_evolve_value}, "
            f"auto_treeshake={cfg.supervisor.enable_auto_treeshake}\n",
            encoding="utf-8",
        )
        _log(f"[Cycle {c}] Strategic synthesis updated.")

        # Human-in-the-loop checkpoint gate
        cur_state = _read_state_json(state_path)
        should_pause = bool(cur_state.get("pause_after_cycle", cfg.supervisor.pause_after_cycle))
        if should_pause and c < cfg.supervisor.cycles:
            existing_steering = (
                (work_dir / "STEERING_GUIDANCE.md").read_text(encoding="utf-8", errors="replace")
                if (work_dir / "STEERING_GUIDANCE.md").is_file()
                else ""
            )
            proposed = (
                existing_steering.rstrip()
                + f"\n\n## Proposed Audit Update (After Cycle {c})\n"
                f"- Continue from verified lemmas and focus on remaining open targets in `Challenge.lean`.\n"
            ).lstrip()
            _write_state(
                "paused",
                c,
                "awaiting_human_approval",
                awaiting_human_approval=True,
                proposed_steering=proposed,
                resume_from_cycle=c + 1,
            )
            _log(f"[Checkpoint] Paused after Cycle {c} — awaiting human-expert approval.")
            return 0

    if cfg.supervisor.enable_tranche_audit:
        _write_state("running", cfg.supervisor.cycles, "tranche_audit")
        _log(f"[Tranche Audit] End-of-tranche audit ({cfg.auditor.model}) completed.")

    _write_state(
        "completed",
        cfg.supervisor.cycles,
        "done",
        awaiting_human_approval=False,
        resume_from_cycle=cfg.supervisor.cycles + 1,
    )
    _log(f"[MockRunner] Campaign '{cfg.campaign_id}' finished cleanly.")
    return 0


def run_campaign_loop(work_dir: Path, dry_run: bool = False) -> int:
    """Runs the configured autonomous proving loop inside `work_dir`."""
    work_dir = Path(work_dir).resolve()
    cfg_path = work_dir / "campaign.json"
    if not cfg_path.is_file():
        for alt in (work_dir / "campaign.yaml", work_dir / "campaign.yml"):
            if alt.is_file():
                cfg_path = alt
                break
    if cfg_path.is_file():
        cfg = CampaignConfig.load(cfg_path)
    else:
        cfg = CampaignConfig(
            campaign_id=_sanitize_campaign_id(work_dir.name),
            name=work_dir.name,
            supervisor=SupervisorPolicy(
                enable_tranche_audit=(work_dir / "ENABLE_CARBON_TRANCHE_AUDIT").is_file()
                or os.environ.get("ENABLE_CARBON_TRANCHE_AUDIT", "0").strip() == "1"
            ),
        )
    _apply_env_endpoint_overrides(cfg)

    if dry_run or cfg.backend_mode == "mock":
        return _run_mock_loop(work_dir, cfg)

    state_path = work_dir / "campaign_state.json"
    synth_path = work_dir / "STRATEGIC_SYNTHESIS.md"

    def _log(msg: str) -> None:
        ts = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        print(f"[{ts}] {msg}", flush=True)

    def _write_state(status: str, cycle: int, phase: str, **extra: Any) -> None:
        cur = _read_state_json(state_path)
        cur.update(
            {
                "status": status,
                "cycle": cycle,
                "max_cycles": cfg.supervisor.cycles,
                "phase": phase,
                "pid": os.getpid() if status == "running" else None,
                "updated_at": _utc_now(),
            }
        )
        cur.update(extra)
        state_path.write_text(json.dumps(cur, indent=2) + "\n", encoding="utf-8")

    initial_state = _read_state_json(state_path)
    start_cycle = max(1, int(initial_state.get("resume_from_cycle", 1)))

    # 1. Pre-Cycle-1 Preflight Gate (only on initial cycle 1)
    if cfg.supervisor.enable_preflight and start_cycle == 1:
        _write_state("running", 0, "preflight")
        _log("[Preflight] Running pre-Cycle-1 Challenge.lean & TestLemmas.lean check...")
        from scripts.preflight_challenge import run_preflight

        pf = run_preflight(work_dir=work_dir, validator_root=cfg.resolved_validator_root())
        if not pf.get("ok"):
            _log(f"[Preflight] FAILED: {pf.get('errors')}")
            _write_state("failed", 0, "preflight_failed")
            return 2
        _log("[Preflight] PASS.")

    # 2. Configure Nexus feature flags & run cycles
    consecutive_zero_decls = 0
    for c in range(start_cycle, cfg.supervisor.cycles + 1):
        _write_state("running", c, "proving", awaiting_human_approval=False)
        before_metrics = parse_library_metrics(work_dir)
        cycle_mode, mode_source = detect_cycle_mode(work_dir, cycle=c)
        eff_iters, eff_repairs = resolve_cycle_budget(
            cycle_mode, cfg.supervisor.iterations_per_cycle, cfg.supervisor.repair_attempts
        )
        _log(
            f"[Cycle {c}/{cfg.supervisor.cycles}] Starting proving cycle "
            f"(tier={cfg.supervisor.tier}, mode={cycle_mode.upper()} via {mode_source}, "
            f"budget={eff_iters}T/{eff_repairs}R, prover={cfg.prover.model}, "
            f"decls={before_metrics['verified_decls']}, closed={before_metrics['closed_targets']}/{before_metrics['total_targets']})"
        )

        # Invoke LeanProver if configured with a reachable API endpoint
        steering_txt = (
            (work_dir / "STEERING_GUIDANCE.md").read_text(encoding="utf-8", errors="replace")
            if (work_dir / "STEERING_GUIDANCE.md").is_file()
            else ""
        )
        challenge_txt = (
            (work_dir / "Challenge.lean").read_text(encoding="utf-8", errors="replace")
            if (work_dir / "Challenge.lean").is_file()
            else ""
        )
        synth_reply = _call_chat_completion(
            cfg.prover,
            "You are a Lean 4 formal theorem prover. Return a concise plan and Lean 4 lemma proof.",
            f"Challenge:\n{challenge_txt[:4000]}\n\nSteering:\n{steering_txt[:2000]}",
        )
        if synth_reply:
            _log(f"[Cycle {c}] Prover returned {len(synth_reply)} chars.")
        else:
            _log(
                f"[Cycle {c}] Prover endpoint `{cfg.prover.base_url}` unavailable or "
                f"`{cfg.prover.api_key_env}` unset; recording cycle diagnostics."
            )

        after_metrics = parse_library_metrics(work_dir)
        delta_decls = after_metrics["verified_decls"] - before_metrics["verified_decls"]
        if delta_decls <= 0:
            consecutive_zero_decls += 1
        else:
            consecutive_zero_decls = 0

        # 3. Stall-triggered diversity branching
        diversity_note = ""
        if (
            cfg.supervisor.enable_diversity_branching
            and consecutive_zero_decls >= cfg.supervisor.stall_threshold
        ):
            _write_state("running", c, "diversity_branching")
            try:
                from core_engine.diversity_brancher import run_stall_diversity_branching

                br = run_stall_diversity_branching(
                    problem_statement=challenge_txt[:3000],
                    steering_guidance=steering_txt[:2000],
                    consecutive_zero_decls=consecutive_zero_decls,
                )
                diversity_note = str(br.get("injected_brief") or br.get("summary") or "")
                _log(f"[Cycle {c}] Diversity branching triggered (stalls={consecutive_zero_decls}).")
            except Exception as exc:
                _log(f"[Cycle {c}] Diversity branching skipped: {exc}")

        # 4. Strategic Synthesis
        _write_state("running", c, "synthesis")
        synthesis_text = _call_chat_completion(
            cfg.synthesizer,
            (
                "You are the Strategic Synthesizer for a Lean 4 proving campaign. "
                "Summarize progress and next subgoals concisely. "
                "SHORTCUT & DOWNSTREAM-SEAM PROTECTION (DEAD_SEAM GATE): Never count or build on a shortcut bridge "
                "theorem whose hypotheses cannot be satisfied by its downstream consumer. Before advancing any bridge "
                "as progress, verify (a) Numeric/Asymptotic Scale Satisfiability (all hypotheses simultaneously "
                "non-vacuous and non-contradictory on the concrete scales) and (b) Downstream Consumer Compatibility "
                "(the next-stage caller actually supplies those exact hypotheses). Tag any failing bridge "
                "`DEAD_SEAM (DO NOT BUILD ON)` and route around it."
            ),
            f"Cycle {c}/{cfg.supervisor.cycles}. Verified decls: {after_metrics['verified_decls']}. "
            f"Closed targets: {after_metrics['closed_targets']}/{after_metrics['total_targets']}.\n"
            f"Diversity note: {diversity_note[:1000]}",
        )
        if not synthesis_text:
            synthesis_text = (
                f"# Strategic Synthesis — {cfg.name}\n\n"
                f"- **Cycle:** {c} / {cfg.supervisor.cycles}\n"
                f"- **Verified Decls:** {after_metrics['verified_decls']} (Δ={delta_decls})\n"
                f"- **Closed Targets:** {after_metrics['closed_targets']} / {after_metrics['total_targets']}\n"
                f"- **Consecutive Zero-Decl Cycles:** {consecutive_zero_decls}\n"
            )
            if diversity_note:
                synthesis_text += f"\n## Diversity Branching Brief\n{diversity_note}\n"
        synth_path.write_text(synthesis_text, encoding="utf-8")

        # 5. Auto tree-shaking check
        if cfg.supervisor.enable_auto_treeshake:
            try:
                ts_res = maybe_auto_treeshake(
                    work_dir=work_dir,
                    cycle=c,
                    validator_root=cfg.resolved_validator_root(),
                )
                if ts_res is not None:
                    _log(f"[Cycle {c}] Auto tree-shake: replaced={ts_res.replaced} pruned={ts_res.pruned_lines} lines")
            except Exception as exc:
                _log(f"[Cycle {c}] Auto tree-shake skipped: {exc}")

        if after_metrics["total_targets"] > 0 and after_metrics["closed_targets"] >= after_metrics["total_targets"]:
            _log(f"[Cycle {c}] All targets closed! Halting loop early.")
            break

        # Human-in-the-loop checkpoint gate after cycle
        cur_state = _read_state_json(state_path)
        should_pause = bool(cur_state.get("pause_after_cycle", cfg.supervisor.pause_after_cycle))
        if should_pause and c < cfg.supervisor.cycles:
            proposed = (
                steering_txt.rstrip()
                + f"\n\n## Proposed Steering Update (After Cycle {c})\n"
                + synthesis_text[:1200]
                + "\n"
            ).lstrip()
            _write_state(
                "paused",
                c,
                "awaiting_human_approval",
                awaiting_human_approval=True,
                proposed_steering=proposed,
                resume_from_cycle=c + 1,
            )
            _log(f"[Checkpoint] Paused after Cycle {c} — awaiting human-expert approval.")
            return 0

    # 6. End-of-tranche Deep Audit via unified `core_engine.steering_auditor`
    audit_requested = (
        cfg.supervisor.enable_tranche_audit
        or (work_dir / "ENABLE_CARBON_TRANCHE_AUDIT").is_file()
        or os.environ.get("ENABLE_CARBON_TRANCHE_AUDIT", "0").strip() == "1"
    )
    skip_auto_audit = os.environ.get("SKIP_AUTO_TRANCHE_AUDIT", "0").strip().lower() in ("1", "true", "yes")
    if audit_requested and not skip_auto_audit:
        _write_state("running", cfg.supervisor.cycles, "tranche_audit")
        audit_model = os.environ.get("TRANCHE_AUDIT_MODEL", "").strip() or cfg.auditor.model
        try:
            meta = run_steering_audit(
                work_dir=work_dir,
                cycle=cfg.supervisor.cycles,
                lookback_cycles=max(5, cfg.supervisor.cycles),
                model=audit_model,
                base_url=cfg.auditor.base_url,
                api_key=cfg.auditor.resolve_api_key(),
                timeout_s=int(cfg.auditor.timeout_seconds),
                validator_root=cfg.resolved_validator_root(),
            )
            _log(
                f"[Tranche Audit] Completed via steering_auditor "
                f"(model={meta.get('model')}, applied_steering={meta.get('applied_steering_update')})."
            )
        except Exception as exc:
            _log(f"[Tranche Audit] steering_auditor fallback ({exc}); recording synthesis summary.")
            charter_path = PROJECT_ROOT / "prompts" / "FRONTIER_CHALLENGE_CHARTER.md"
            charter_txt = (
                "\n\n" + charter_path.read_text(encoding="utf-8", errors="replace").strip()
                if charter_path.is_file()
                else ""
            )
            audit_text = _call_chat_completion(
                cfg.auditor,
                (
                    "You are the End-of-Tranche Deep Auditor. Review the campaign synthesis, check for wrapper churn, "
                    "vacuous hypotheses, and degenerate definitions, and recommend strategic pivots. "
                    "MANDATORY SHORTCUT & DOWNSTREAM-CONSUMER SEAM GATE (DEAD_SEAM & ANTI-HOLLOW-WRAPPER AUDIT): A theorem compiling with "
                    "0 sorry is NOT progress if its downstream consumer can never call it."
                    + charter_txt
                ),
                synth_path.read_text(encoding="utf-8", errors="replace") if synth_path.is_file() else "",
            )
            if audit_text:
                with open(synth_path, "a", encoding="utf-8") as f:
                    f.write(f"\n\n## End-of-Tranche Deep Audit ({audit_model})\n{audit_text}\n")

    _write_state("completed", cfg.supervisor.cycles, "done")
    _log(f"Campaign '{cfg.campaign_id}' tranche completed.")
    return 0


# ---------------------------------------------------------------------------
# Unified Task-File Autonomous Proving Loop (Full Battle-Tested Engine)
# ---------------------------------------------------------------------------

_TRACK_CHARTERS: Dict[str, str] = {
    "qwen": (
        "\n\n## PARALLEL TRACK CHARTER (`track_qwen` — COMPUTATIONAL WITNESS & CONCRETE CASES)\n"
        "- You are running in parallel with sibling track `track_muse`.\n"
        "- Own fast Python/`gcc -O3` computational search, witness/counterexample discovery, "
        "`decide`/`norm_num` finite checks, and concrete arithmetic helper lemmas.\n"
        "- Avoid duplicating abstract Mathlib structural plumbing unless closing `theorem target` directly.\n"
    ),
    "muse": (
        "\n\n## PARALLEL TRACK CHARTER (`track_muse` — STRUCTURAL LEAN 4 & TARGET ASSEMBLY)\n"
        "- You are running in parallel with sibling track `track_qwen`.\n"
        "- Own formal Mathlib structural bridges, algebraic/typeclass invariants, reduction lemmas, "
        "and `theorem target` assembly.\n"
        "- Avoid spending turns on brute-force numerical/C searches that `track_qwen` is running in parallel.\n"
    ),
}


def query_synthesis_ladder(
    system_prompt: str,
    user_prompt: str,
    *,
    primary_model: Optional[str] = None,
    base_url: Optional[str] = None,
    api_key: Optional[str] = None,
    fast_final_sync: bool = False,
    log_fn: Optional[Callable[[str], None]] = None,
) -> str:
    """Invokes strategic synthesis via SSE streaming using strictly pure-provider fallback ladders."""
    _log = log_fn or (lambda m: print(m, flush=True))
    xhigh_t = int(os.getenv("SYNTH_XHIGH_TIMEOUT", os.getenv("NEON_XHIGH_TIMEOUT", "1200")))
    carbon_t = int(os.getenv("SYNTH_CARBON_TIMEOUT", os.getenv("CARBON_HIGH_TIMEOUT", "900")))
    high_t = int(os.getenv("SYNTH_HIGH_TIMEOUT", "600"))
    med_t = int(os.getenv("SYNTH_MEDIUM_TIMEOUT", "180"))
    include_carbon = os.getenv("SYNTH_INCLUDE_CARBON", "0").strip().lower() in ("1", "true", "yes")

    chosen_primary = (
        (primary_model or "").strip()
        or os.getenv("SYNTH_PRIMARY_MODEL", "").strip()
        or os.getenv("PROOF_HARNESS_SYNTHESIZER_MODEL", "").strip()
        or "gemini-4-neon-high"
    )
    ladder = build_synthesis_ladder(
        chosen_primary,
        fast_final_sync=fast_final_sync,
        include_carbon=include_carbon,
        xhigh_timeout=xhigh_t,
        carbon_timeout=carbon_t,
        high_timeout=high_t,
        medium_timeout=med_t,
    )

    raw_url = (
        (base_url or "").strip()
        or os.getenv("PROOF_HARNESS_SYNTHESIZER_BASE_URL", "").strip()
        or os.getenv("AGY_WRAPPER_URL", "").strip()
        or "http://127.0.0.1:8091/v1/chat/completions"
    ).rstrip("/")
    url = raw_url if raw_url.endswith("/chat/completions") else f"{raw_url}/chat/completions"
    is_local_wrapper = "127.0.0.1:8091" in url or "localhost:8091" in url
    eff_key = (
        (api_key or "").strip()
        or os.getenv("SYNTHESIZER_API_KEY", "").strip()
        or ("agy-local-key" if is_local_wrapper else os.getenv("OPENAI_API_KEY", "").strip())
    )

    best_partial_model = ""
    best_partial_content = ""
    best_partial_reasoning = ""

    for model_name, timeout_s in ladder:
        has_handoff = bool(best_partial_content or best_partial_reasoning)
        if has_handoff and model_name in ("gemini-4-carbon-high", "gemini-4-neon-high"):
            continue
        handoff_note = f" [salvage-finalizing {best_partial_model} partial stream]" if has_handoff else ""
        _log(f"Querying {model_name} for strategic synthesis via SSE (timeout {timeout_s}s){handoff_note}...")

        effective_user_prompt = user_prompt
        if has_handoff:
            parts = []
            if best_partial_reasoning:
                parts.append(
                    f"=== PARTIAL DEEP-REASONING TRACE FROM {best_partial_model} (TRUNCATED AT TIMEOUT) ===\n"
                    f"{best_partial_reasoning[-8000:]}"
                )
            if best_partial_content:
                parts.append(
                    f"=== PARTIAL STRATEGIC BRIEF DRAFT FROM {best_partial_model} (INCOMPLETE — FINALIZE) ===\n"
                    f"{best_partial_content[-10000:]}"
                )
            effective_user_prompt = (
                user_prompt
                + "\n\n"
                + "\n\n".join(parts)
                + "\n\nINSTRUCTION: Synthesize, verify, and COMPLETE the above unfinished high-effort draft "
                "into a single cohesive, complete strategic brief."
            )

        req_body: Dict[str, Any] = {
            "model": model_name,
            "stream": True,
            "messages": [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": effective_user_prompt},
            ],
            "max_tokens": 8192,
        }
        headers = {"Content-Type": "application/json"}
        if eff_key:
            headers["Authorization"] = f"Bearer {eff_key}"
        if is_local_wrapper:
            req_body["disable_ladder"] = True
            headers["X-Agy-No-Ladder"] = "true"

        req = urllib.request.Request(
            url,
            headers=headers,
            data=json.dumps(req_body).encode("utf-8"),
        )
        chunks: List[str] = []
        reasoning_chunks: List[str] = []
        try:
            t0 = time.time()
            deadline = t0 + timeout_s
            with urllib.request.urlopen(req, timeout=min(45, timeout_s)) as resp:
                while True:
                    if time.time() > deadline:
                        raise TimeoutError(f"SSE wall-clock timeout ({timeout_s}s)")
                    raw_line = resp.readline()
                    if not raw_line:
                        break
                    line = raw_line.decode("utf-8", errors="replace").strip()
                    if not line or line.startswith(":"):
                        continue
                    if line.startswith("data:"):
                        payload = line[5:].strip()
                        if payload == "[DONE]":
                            break
                        try:
                            obj = json.loads(payload)
                            delta = obj.get("choices", [{}])[0].get("delta", {})
                            piece = delta.get("content")
                            if piece:
                                chunks.append(piece)
                            r_piece = delta.get("reasoning_content") or delta.get("reasoning")
                            if r_piece:
                                reasoning_chunks.append(r_piece)
                        except json.JSONDecodeError:
                            continue
            elapsed = time.time() - t0
            content = "".join(chunks).strip()
            if content:
                _log(f"{model_name} strategic brief generated successfully in {elapsed:.1f}s ({len(content)} chars).")
                return content
            _log(f"{model_name} returned empty content. Backing off to next same-provider model in ladder...")
        except Exception as e:
            partial_c = "".join(chunks).strip()
            partial_r = "".join(reasoning_chunks).strip()
            if len(partial_c) + len(partial_r) >= 200 and (
                len(partial_c) + len(partial_r) > len(best_partial_content) + len(best_partial_reasoning)
            ):
                best_partial_model = model_name
                best_partial_content = partial_c
                best_partial_reasoning = partial_r
                _log(
                    f"{model_name} timed out/interrupted ({e}) after streaming "
                    f"{len(partial_c)} content + {len(partial_r)} reasoning chars; handing off partial draft."
                )
            else:
                _log(f"{model_name} invocation failed/timed out ({e}). Backing off to next model in ladder...")
    if best_partial_content:
        _log(
            f"All fallback tiers failed; returning partial {best_partial_model} brief ({len(best_partial_content)} chars)."
        )
        return best_partial_content
    _log("All models in strategic synthesis ladder failed; retaining current prompt.")
    return ""


def _tree_rss_kb(root_pid: int) -> int:
    """Computes total resident memory (KiB) for `root_pid` and its child processes via `/proc`."""
    total = 0
    try:
        pids = {root_pid}
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            try:
                with open(f"/proc/{entry}/status", "r", encoding="utf-8", errors="ignore") as sf:
                    ppid = None
                    rss = 0
                    for ln in sf:
                        if ln.startswith("PPid:"):
                            ppid = int(ln.split()[1])
                        elif ln.startswith("VmRSS:"):
                            rss = int(ln.split()[1])
                    pid_i = int(entry)
                    if pid_i == root_pid or ppid in pids:
                        pids.add(pid_i)
                        total += rss
            except OSError:
                continue
    except Exception:
        pass
    return total


def _extract_last_validity(cycle_log: Path) -> str:
    if not cycle_log.is_file():
        return ""
    try:
        tail = cycle_log.read_text(encoding="utf-8", errors="replace")[-8192:]
        matches = re.findall(r"Validity\s+\[[^\]]*\]\s+([0-9.]+).*?Completeness=([0-9.]+)", tail)
        if matches:
            val, comp = matches[-1]
            return f"Validity {val} / Completeness {comp}"
    except Exception:
        pass
    return ""


def _resolve_prover_script(work_dir: Path, explicit: Optional[Path] = None) -> Optional[Path]:
    """Resolves the prover runner script cleanly without hardcoding any private paths."""
    if explicit is not None:
        p = Path(explicit).expanduser().resolve()
        if p.is_file():
            return p
    env_p = os.environ.get("PROOF_HARNESS_PROVER_SCRIPT", "").strip()
    if env_p:
        p = Path(env_p).expanduser().resolve()
        if p.is_file():
            return p
    for cand in (
        work_dir / "run_conjectures_prover.py",
        work_dir.parent / "run_conjectures_prover.py",
        PROJECT_ROOT / "scripts" / "run_lean_prover.py",
    ):
        if cand.is_file():
            return cand.resolve()
    return None


def _build_concise_synthesis_prompt(
    *,
    problem_label: str,
    task_id: str,
    cycle: int,
    validation_summary: str,
    recent_log_diagnostics: str,
    main_code: str,
    lib_names: List[str],
    library_name: str,
) -> str:
    diag_snippet = recent_log_diagnostics[-1500:] if len(recent_log_diagnostics) > 1500 else recent_log_diagnostics
    code_lines = main_code.splitlines()
    target_idx = -1
    for idx, line in enumerate(code_lines):
        if "theorem target" in line or "non_fermat" in line:
            target_idx = max(0, idx - 15)
            break
    if target_idx != -1:
        candidate_snippet = "\n".join(code_lines[target_idx : target_idx + 65])
    else:
        candidate_snippet = "\n".join(code_lines[-60:]) if len(code_lines) > 60 else main_code
    available_tail = lib_names[-40:] if len(lib_names) > 40 else lib_names

    return f"""PROBLEM: {problem_label} ({task_id})
CYCLE {cycle} OUTCOME & VALIDATION:
Validation Summary: {validation_summary}

LATEST COMPILER FAILURE SNIPPET:
```text
{diag_snippet}
```

RELEVANT CANDIDATE CODE:
```lean
{candidate_snippet}
```

PRELOADED VERIFIED DECLARATIONS IN {library_name} ({len(lib_names)} total, IN SCOPE ABOVE Main.lean):
{available_tail}

OBJECTIVE FOR SECTION 4 REWRITE (DECISIVE SINGLE-CYCLE ROUTER — DO NOT OVERTHINK):
- Commit quickly to ONE concrete next-cycle frontier subgoal (at most 2–4 targeted lemma signatures with 1–3 line tactic/math hints).
- Maintain a `0 sorry` top-down conditional bridge (`lemma c{cycle + 1}_target_of_open_gap`) exploiting mathematical slack where possible.
- If the active door hit a classical barrier, mark it `BLOCKED (CLASSICAL BARRIER)`, emit `CLASSICAL_BARRIER_ALERT: <concise reason>`, and pivot.
- Whenever all bricks for the next master bridge are ALREADY verified in `{library_name}`, emit `CYCLE_MODE: WIRING` near the top of Section 4; otherwise emit `CYCLE_MODE: STANDARD` (or omit it).
- Keep Section 4 compact (4,000–8,000 chars max).
1. Start literally with:
   '4. MATHEMATICAL ARSENAL & FRONTIER PLAN (PRELOADED LIBRARY IN SCOPE):'
   Remind the prover NOT to re-declare existing library helpers in `Main.lean`.
2. Enforce the Vacuous-Hypothesis & Downstream-Consumer Seam (`DEAD_SEAM`) Gate before prescribing any lemma signature.
3. Diagnose the single sharpest mathematical or Lean 4 compiler bottleneck from Cycle {cycle} and specify 2–4 next-cycle lemma signatures.
4. Output ONLY the replacement text for Section 4 (starting literally with '4. MATHEMATICAL ARSENAL').
"""


def _build_full_synthesis_prompt(
    *,
    problem_label: str,
    task_id: str,
    cycle: int,
    validation_summary: str,
    recent_log_diagnostics: str,
    main_code: str,
    lib_names: List[str],
    library_name: str,
    base_instructions: str,
    prev_section_4_compact: str,
) -> str:
    return f"""PROBLEM: {problem_label} ({task_id})
CYCLE {cycle} OUTCOME & VALIDATION:
Validation Summary: {validation_summary}

RECENT PROVER SESSION LOG & COMPILER DIAGNOSTICS (last 4,000 chars):
```text
{recent_log_diagnostics}
```

CURRENT CANDIDATE Main.lean:
```lean
{main_code[:4000]}
```

CURRENT VERIFIED DECLARATIONS IN {library_name} ({len(lib_names)} total, PRELOADED IN SCOPE ABOVE Main.lean):
{lib_names[:60]}

BASE TASK SPECIFICATION & LEAN 4 CONSTRAINTS:
{base_instructions}

PREVIOUS CYCLE STRATEGY SUMMARY (compacted):
{prev_section_4_compact}

INSTRUCTIONS FOR SECTION 4 REWRITE:
1. Start literally with:
   '4. MATHEMATICAL ARSENAL & FRONTIER PLAN (PRELOADED LIBRARY IN SCOPE):'
2. Note whether `{library_name}` is preloaded in scope above `Main.lean`, so the prover must NOT re-declare existing library helpers in `Main.lean`.
3. Enforce the Vacuous-Hypothesis, Classical-Barrier, and `DEAD_SEAM` Gates, update `BLOCKED / EXHAUSTED DIRECTIONS`, and provide concrete Lean 4 witness/tactic skeletons.
4. Output ONLY the replacement text for Section 4 (starting literally with '4. MATHEMATICAL ARSENAL').
"""


def run_task_file_loop(
    *,
    work_dir: Path,
    task_file: Optional[Path] = None,
    cycles: int = 10,
    max_cycle: Optional[int] = None,
    iterations_per_cycle: int = 6,
    repair_attempts: int = 4,
    allow_overtime: bool = False,
    prompt_mode: str = "concise",
    prover_env_file: Optional[str] = None,
    prover_base_url: Optional[str] = None,
    prover_api_key: Optional[str] = None,
    prover_model: Optional[str] = None,
    prover_script: Optional[Path] = None,
    escalation_model: Optional[str] = None,
    escalation_base_url: Optional[str] = None,
    escalation_api_key: Optional[str] = None,
    skeleton_model: Optional[str] = None,
    skeleton_base_url: Optional[str] = None,
    skeleton_api_key: Optional[str] = None,
    track: str = "",
    restart_cycle: Optional[int] = None,
    validator_root: Optional[Path] = None,
) -> int:
    """Unified battle-tested autonomous proving loop for task-file / frontier campaigns.

    Preserves 100% parity with legacy research loops:
    - Parallel track isolation (`--track`)
    - `TestLemmas.lean` pre-flight compilation gate
    - Smart Resume (`cycle_<k>.state.json` + `.ckpt.json`)
    - `WIRING` mode auto-detection & elevated turn/repair budget
    - UMA RSS safety watchdog (`PROVER_MAX_RSS_GB`)
    - Incremental `.olean` library certification (`core_engine.library_aggregator`)
    - Fail-safe periodic auto tree-shaking (`core_engine.tree_shaker`)
    - Stall detector & diversity branching (`core_engine.diversity_brancher`)
    - Pure-provider strategic synthesis ladder (`query_synthesis_ladder`)
    - End-of-tranche deep audit (`core_engine.steering_auditor`)
    """
    base_dir = Path(work_dir).resolve()
    track_name = (track or "").strip()
    if track_name:
        effective_work_dir = base_dir / "tracks" / f"track_{track_name}"
        effective_work_dir.mkdir(parents=True, exist_ok=True)
        for seed_name in ("CARBON_SYSTEM_PROMPT.md", "STEERING_GUIDANCE.md", "milestones.json"):
            src_f = base_dir / seed_name
            dst_f = effective_work_dir / seed_name
            if not dst_f.is_file():
                if src_f.is_file():
                    shutil.copy2(src_f, dst_f)
                elif seed_name == "STEERING_GUIDANCE.md" and track_name.lower() in _TRACK_CHARTERS:
                    dst_f.write_text("", encoding="utf-8")
                if seed_name == "STEERING_GUIDANCE.md" and track_name.lower() in _TRACK_CHARTERS and dst_f.is_file():
                    existing_sg = dst_f.read_text(encoding="utf-8")
                    if "PARALLEL TRACK CHARTER" not in existing_sg:
                        dst_f.write_text(existing_sg.rstrip() + _TRACK_CHARTERS[track_name.lower()], encoding="utf-8")
        if not list(effective_work_dir.glob("task_*.json")):
            for src_t in sorted(base_dir.glob("task_*.json")):
                shutil.copy2(src_t, effective_work_dir / src_t.name)
    else:
        effective_work_dir = base_dir
        effective_work_dir.mkdir(parents=True, exist_ok=True)

    logs_dir = effective_work_dir / "archive" / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    loop_log = logs_dir / "autonomous_loop_execution.log"
    main_lean = effective_work_dir / "Main.lean"
    state_path = effective_work_dir / "campaign_state.json"
    vroot = Path(validator_root or DEFAULT_VALIDATOR_ROOT)

    resolved_task = resolve_task_file(effective_work_dir, task_file)
    if resolved_task is None and track_name:
        resolved_task = resolve_task_file(base_dir, None)
    if resolved_task is None:
        resolved_task = effective_work_dir / "task.json"
    library_file = resolve_library_file(effective_work_dir)
    resolved_prover_script = _resolve_prover_script(effective_work_dir, explicit=prover_script)

    problem_label = effective_work_dir.name
    task_id = ""
    if resolved_task.is_file():
        try:
            tdata = json.loads(resolved_task.read_text(encoding="utf-8"))
            task_id = str(tdata.get("subnet66_task_id") or tdata.get("task_id") or "").strip()
            problem_label = str(tdata.get("task_id") or problem_label)
        except Exception:
            pass
    task_slug = task_id or problem_label

    def _log(msg: str) -> None:
        now_str = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
        prefix = f"[Track {track_name}] " if track_name else ""
        line = f"[{now_str}] {prefix}{msg}"
        print(line, flush=True)
        logs_dir.mkdir(parents=True, exist_ok=True)
        with open(loop_log, "a", encoding="utf-8") as f:
            f.write(line + "\n")

    def _sync_preload_env() -> None:
        if library_file.is_file():
            os.environ["CONJECTURES_PRELOAD_LIB"] = str(library_file)
            os.environ["ERDOS985_PRELOAD_LIB"] = str(library_file)
        else:
            os.environ.pop("CONJECTURES_PRELOAD_LIB", None)
            os.environ.pop("ERDOS985_PRELOAD_LIB", None)

    def _sync_campaign_state(status: str, cyc: int, phase: str, max_c: int) -> None:
        cur = _read_state_json(state_path)
        cur.update(
            {
                "status": status,
                "cycle": cyc,
                "max_cycles": max_c,
                "phase": phase,
                "pid": os.getpid() if status == "running" else None,
                "updated_at": _utc_now(),
            }
        )
        try:
            state_path.write_text(json.dumps(cur, indent=2) + "\n", encoding="utf-8")
        except Exception:
            pass

    def _send_tg(html_text: str, scope: str = "per_cycle") -> None:
        cfg_candidates = [effective_work_dir / "telegram_config.json", base_dir.parent / "telegram_config.json"]
        if resolved_prover_script is not None:
            cfg_candidates.append(resolved_prover_script.parent / "telegram_config.json")
        defaults = {
            "enabled": True,
            "per_turn": False,
            "per_cycle": False,
            "per_synthesis": False,
            "paused": False,
            "target_met": True,
            "published": True,
            "parked_at_wall": True,
        }
        enabled_for_scope = defaults.get(scope, True)
        for cp in cfg_candidates:
            if cp.is_file():
                try:
                    cfg_t = json.loads(cp.read_text(encoding="utf-8"))
                    if isinstance(cfg_t, dict):
                        if not cfg_t.get("enabled", True):
                            return
                        enabled_for_scope = bool(cfg_t.get(scope, defaults.get(scope, True)))
                        break
                except Exception:
                    pass
        if not enabled_for_scope:
            return
        try:
            from core_engine.telegram import load_telegram_credentials, send_telegram_message

            token, chat_id = load_telegram_credentials()
            if track_name:
                html_text = f"<b>[Track {track_name}]</b> {html_text}"
            send_telegram_message(token, chat_id, html_text)
        except Exception:
            pass

    def _run_kernel_validation() -> Tuple[bool, str]:
        if not main_lean.is_file():
            return False, "Main.lean not found"
        code = main_lean.read_text(encoding="utf-8", errors="replace")
        # Prefer the prover script's validator if available (preserves custom_bundle & Subnet 66 policy checks)
        if resolved_prover_script is not None and resolved_prover_script.name == "run_conjectures_prover.py":
            try:
                pdir = str(resolved_prover_script.parent)
                if pdir not in sys.path:
                    sys.path.insert(0, pdir)
                from run_conjectures_prover import find_task_bundle_dir, verify_subnet66_candidate

                local_bundle = effective_work_dir / "task_bundle"
                bundle_dir = (
                    local_bundle
                    if (local_bundle / "manifest.json").is_file()
                    else (find_task_bundle_dir(task_id) if task_id else None)
                )
                if bundle_dir is not None:
                    res = verify_subnet66_candidate(code, task_bundle_dir=bundle_dir, timeout=300.0)
                    summary = (
                        f"Passed={res.passed} | Status={res.status} | "
                        f"Theorems={res.theorems_found} | Issues={res.issues_summary}"
                    )
                    return res.passed, summary
            except Exception as exc:
                _log(f"Validator helper fallback ({exc}); using core_engine.lean_prover.verify_lean4_kernel.")
        try:
            from core_engine.lean_prover import verify_lean4_kernel

            vres = verify_lean4_kernel(code, timeout=300.0)
            summary = (
                f"Passed={vres.passed} | Status={vres.status} | "
                f"Theorems={vres.theorems_found} | Issues={vres.issues_summary}"
            )
            return vres.passed, summary
        except Exception as exc:
            return False, f"Validation error: {exc}"

    def _run_aggregation() -> bool:
        _log("Running core_engine.library_aggregator to consolidate and kernel-certify library...")
        try:
            res = aggregate_library(
                work_dir=effective_work_dir,
                task_file=resolved_task if resolved_task.is_file() else None,
                library_file=library_file,
                validator_root=vroot,
            )
            _sync_preload_env()
            if res.get("kernel_ok"):
                _log("Aggregator completed successfully.")
                return True
            _log("Aggregator finished without clean kernel verification.")
            return False
        except Exception as exc:
            _log(f"Aggregator warning: {exc}")
            return False

    def _maybe_treeshake(cyc: int) -> bool:
        if not is_auto_treeshake_enabled() or not library_file.is_file():
            return False
        try:
            lib_lines = len(library_file.read_text(encoding="utf-8", errors="replace").splitlines())
            tstate = load_treeshake_state(effective_work_dir)
            triggered, why = should_trigger_treeshake(lib_lines, cyc, tstate)
            if not triggered:
                return False
            _log(f"🌳 Auto Tree-Shake triggered at Cycle {cyc} ({why})...")
            ts_res = maybe_auto_treeshake(
                effective_work_dir,
                cycle=cyc,
                library_path=library_file,
                validator_root=vroot,
            )
            if ts_res is not None and ts_res.replaced:
                _sync_preload_env()
                _log(
                    f"🌳 Auto Tree-Shake COMPLETE: {ts_res.original_lines} -> {ts_res.new_lines} lines "
                    f"(-{ts_res.pruned_lines} lines, {ts_res.pruned_decls}/{ts_res.original_decls} decls parked)."
                )
                return True
            if ts_res is not None:
                _log(f"🌳 Auto Tree-Shake skipped/reverted (original untouched): {ts_res.reason}")
        except Exception as exc:
            _log(f"Warning: Auto Tree-Shake error (original library untouched): {exc}")
        return False

    def _is_audit_queued() -> bool:
        if (effective_work_dir / "ENABLE_CARBON_TRANCHE_AUDIT").is_file():
            return True
        if os.environ.get("ENABLE_CARBON_TRANCHE_AUDIT", "0").strip() == "1":
            return True
        ac_file = base_dir.parent.parent / "supervisor" / "auto_continue.json"
        if ac_file.is_file():
            try:
                ac = json.loads(ac_file.read_text(encoding="utf-8"))
                mode = str((ac.get(effective_work_dir.name) or {}).get("mode", "off")).lower()
                if mode in {"carbon", "carbon+neon", "carbon+muse"}:
                    return True
            except Exception:
                pass
        return False

    def _synthesize_and_update(
        cyc: int,
        validation_summary: str,
        cycle_log: Optional[Path],
        fast_final_sync: bool = False,
    ) -> None:
        if not resolved_task.is_file():
            return
        _log(f"Launching pure-provider strategic synthesis after Cycle {cyc} (mode: {prompt_mode})...")
        main_code = main_lean.read_text(encoding="utf-8", errors="replace") if main_lean.is_file() else "No Main.lean"
        recent_diag = "No session log available."
        if cycle_log and cycle_log.is_file():
            try:
                recent_diag = cycle_log.read_text(encoding="utf-8", errors="replace")[-4000:]
            except Exception:
                pass
        lib_code = library_file.read_text(encoding="utf-8", errors="replace") if library_file.is_file() else ""
        lib_names = [
            ln.split()[1]
            for ln in lib_code.splitlines()
            if ln.startswith(("theorem ", "lemma ", "def ")) and len(ln.split()) >= 2
        ]
        task_json = json.loads(resolved_task.read_text(encoding="utf-8"))
        current_prompt = task_json.get("prompt", "")
        m_s4 = re.search(r"\n4\.\s+MATHEMATICAL ARSENAL\b", current_prompt)
        if m_s4:
            base_instructions = current_prompt[: m_s4.start()].strip()
            prev_s4 = current_prompt[m_s4.start() :].strip()
            prev_s4_compact = prev_s4[-3000:] if len(prev_s4) > 3000 else prev_s4
        else:
            base_instructions = current_prompt.strip()
            prev_s4_compact = "None."

        dead_seam_rule = (
            "\n\nUNIVERSAL MATHEMATICAL STRATEGY:\n"
            "- Enforce Top-Down Conditional Bridges, Slack Weakening, Analytical Toy-Setting Gate, "
            "Classical-Barrier Circuit Breaker, and the `DEAD_SEAM` / `HOLLOW_WRAPPER` Gate: never build on "
            "a shortcut bridge whose hypotheses are unsatisfiable or uncallable by its downstream consumer.\n"
        )
        system_prompt = (
            f"You are an elite mathematical logician and Lean 4 formalization strategist working on "
            f"{problem_label} ({task_id}). Analyze compiler diagnostics, unsolved goals, and candidate code "
            "to produce a sharpened Section 4 (starting literally with '4. MATHEMATICAL ARSENAL'). "
            f"CRITICAL: `{library_file.name}` IS PRELOADED in scope directly above `Main.lean`."
            + dead_seam_rule
        )
        for sys_cand in (effective_work_dir / "CARBON_SYSTEM_PROMPT.md", base_dir / "CARBON_SYSTEM_PROMPT.md"):
            if sys_cand.is_file():
                try:
                    custom_sys = sys_cand.read_text(encoding="utf-8").strip()
                    if custom_sys:
                        if "UNIVERSAL MATHEMATICAL STRATEGY" not in custom_sys:
                            custom_sys += dead_seam_rule
                        system_prompt = custom_sys
                        break
                except Exception:
                    pass

        if prompt_mode == "concise":
            user_prompt = _build_concise_synthesis_prompt(
                problem_label=problem_label,
                task_id=task_id,
                cycle=cyc,
                validation_summary=validation_summary,
                recent_log_diagnostics=recent_diag,
                main_code=main_code,
                lib_names=lib_names,
                library_name=library_file.name,
            )
        else:
            user_prompt = _build_full_synthesis_prompt(
                problem_label=problem_label,
                task_id=task_id,
                cycle=cyc,
                validation_summary=validation_summary,
                recent_log_diagnostics=recent_diag,
                main_code=main_code,
                lib_names=lib_names,
                library_name=library_file.name,
                base_instructions=base_instructions,
                prev_section_4_compact=prev_s4_compact,
            )

        # Inject STEERING_GUIDANCE.md, TACTICAL_STEERING.md, VERIFIED_WITNESS.json, milestones, guards
        steering_file = effective_work_dir / "STEERING_GUIDANCE.md"
        if steering_file.is_file():
            st_raw = steering_file.read_text(encoding="utf-8", errors="replace").strip()
            active_st = "\n".join(ln for ln in st_raw.splitlines() if not ln.strip().startswith("#")).strip()
            if active_st:
                user_prompt += (
                    "\n\n=======================================================\n"
                    "🚨 HIGH-PRIORITY HUMAN OPERATOR STEERING GUIDANCE (LIVE INJECTED):\n"
                    f"{active_st}\n"
                    "=======================================================\n"
                )
        tactical_file = effective_work_dir / "TACTICAL_STEERING.md"
        if tactical_file.is_file():
            tac_txt = tactical_file.read_text(encoding="utf-8", errors="replace").strip()[:4000]
            if tac_txt:
                user_prompt += (
                    "\n\n=======================================================\n"
                    "🎯 MID-TRANCHE TACTICAL STEERING:\n"
                    f"{tac_txt}\n"
                    "=======================================================\n"
                )
        witness_file = effective_work_dir / "VERIFIED_WITNESS.json"
        if witness_file.is_file():
            wit_txt = witness_file.read_text(encoding="utf-8", errors="replace").strip()[:5000]
            if wit_txt:
                user_prompt += (
                    "\n\n=======================================================\n"
                    f"🏆 PURE CERTIFICATE VERIFIER MODE (VERIFIED_WITNESS.json):\n{wit_txt}\n"
                    "=======================================================\n"
                )

        # Open milestones hint + Anti-Hollow-Milestone rule
        ms_prog = compute_milestone_progress(effective_work_dir, library_file=library_file, problem_label=problem_label)
        if ms_prog.get("has_milestones"):
            open_ms_lines: List[str] = []
            for item in ms_prog.get("items", []):
                if not item.get("completed"):
                    open_ms_lines.append(f"- [{item.get('weight', 0)}%] {item.get('name', '?')}")
            if open_ms_lines:
                user_prompt += (
                    "\n\n=== OPEN MILESTONES (milestones.json — ANTI-HOLLOW-MILESTONE RULE) ===\n"
                    "NEVER prescribe a `*_uncond` / milestone-closing name for a wrapper with open internal hypotheses "
                    "or uncallable shifted/idealized assumptions:\n"
                    + "\n".join(open_ms_lines)
                    + "\n"
                )

        # Harness guard enrichments
        try:
            from core_engine.lean_harness_guards import (
                classify_lean_failure_triage,
                format_compact_library_toc,
                format_computational_witness_briefing,
                format_obstructions_briefing,
                retrieve_cached_arxiv_briefing,
            )

            triage_txt = classify_lean_failure_triage(recent_diag, validation_summary, lib_names)
            if triage_txt:
                user_prompt += f"\n\n{triage_txt}\n"
            obs_txt = format_obstructions_briefing(effective_work_dir)
            if obs_txt:
                user_prompt += obs_txt
            comp_txt = format_computational_witness_briefing(effective_work_dir)
            if comp_txt:
                user_prompt += comp_txt
            toc_txt = format_compact_library_toc(library_file, max_recent=15)
            if toc_txt:
                user_prompt += toc_txt
            arxiv_txt = retrieve_cached_arxiv_briefing(effective_work_dir, base_instructions)
            if arxiv_txt:
                user_prompt += arxiv_txt
        except Exception as exc:
            _log(f"Warning: Harness guard enrichment skipped: {exc}")

        try:
            from core_engine.reference_lib import format_reference_libs_briefing

            ref_brief = format_reference_libs_briefing(work_dir=effective_work_dir)
            if ref_brief:
                user_prompt += ref_brief
        except Exception:
            pass

        synth_resp = query_synthesis_ladder(
            system_prompt,
            user_prompt,
            fast_final_sync=fast_final_sync,
            log_fn=_log,
        )
        if not synth_resp:
            _log("Strategic synthesis returned empty response; retaining current prompt.")
            return

        brief_log = logs_dir / f"cycle_{cyc}_neon_strategic_brief.log"
        brief_log.write_text(synth_resp, encoding="utf-8")
        _log(f"Saved full strategic brief to: {brief_log.name} ({len(synth_resp)} chars)")

        m_barrier = re.search(r"CLASSICAL_BARRIER_ALERT\s*:\s*([^\n]+)", synth_resp)
        if m_barrier:
            _log(f"⚠️ CLASSICAL BARRIER ALERT (Cycle {cyc}): {m_barrier.group(1).strip()[:240]}")

        s4_start = synth_resp.find("4. MATHEMATICAL ARSENAL")
        new_s4 = synth_resp[s4_start:].strip() if s4_start != -1 else synth_resp.strip()
        m_cur = re.search(r"\n4\.\s+MATHEMATICAL ARSENAL\b", current_prompt)
        updated_prompt = (
            current_prompt[: m_cur.start()].rstrip() + "\n\n" + new_s4
            if m_cur
            else current_prompt + "\n\n" + new_s4
        )
        task_json["prompt"] = updated_prompt
        tmp_task = resolved_task.with_suffix(resolved_task.suffix + f".{os.getpid()}.tmp")
        tmp_task.write_text(json.dumps(task_json, indent=2), encoding="utf-8")
        os.replace(tmp_task, resolved_task)
        _log(f"Updated {resolved_task.name} with strategic brief.")

    _sync_preload_env()
    if restart_cycle is not None:
        clear_cycle_artifacts(effective_work_dir, restart_cycle, task_slug)

    start_cycle, resume_state = find_resume_cycle(effective_work_dir, task_slug, task_file=resolved_task)
    end_cycle = max_cycle if max_cycle is not None else (start_cycle + cycles - 1)
    resume_desc = (
        f"resuming Cycle {start_cycle} at phase={resume_state.get('phase')}"
        if resume_state.get("phase") not in ("not_started", "done")
        else "earlier completed cycles preserved"
    )
    _log(
        f"Starting Unified Autonomous Proving Batch ({problem_label} | {task_slug}): "
        f"Cycles {start_cycle} to {end_cycle} ({resume_desc}). WorkDir={effective_work_dir} | "
        f"Mode: {prompt_mode} | Prover: {prover_model or 'env-default'} @ {prover_base_url or 'env-default'}"
    )

    # Pre-flight TestLemmas.lean check
    test_lemmas_path = effective_work_dir / "TestLemmas.lean"
    if test_lemmas_path.is_file():
        _log(f"[TestLemmas Pre-Flight] Verifying {test_lemmas_path.name} before launching cycles...")
        from scripts.preflight_challenge import run_preflight

        pf = run_preflight(work_dir=effective_work_dir, task_json=resolved_task if resolved_task.is_file() else None, validator_root=vroot)
        if not pf.get("ok"):
            _log(f"[TestLemmas Pre-Flight] FAIL: {pf.get('errors')}")
            _sync_campaign_state("failed", start_cycle, "preflight_failed", end_cycle)
            return 2
        _log("[TestLemmas Pre-Flight] PASS.")

    for cycle in range(start_cycle, end_cycle + 1):
        c_resume = resume_state if cycle == start_cycle else {"cycle": cycle, "phase": "not_started"}
        resume_phase = str(c_resume.get("phase", "not_started"))
        action_tag = f" [RESUME:{resume_phase}]" if resume_phase not in ("not_started", "done") else ""
        _log("====================================================================")
        _log(f"=== {problem_label} HYBRID PROVING LOOP: CYCLE {cycle}/{end_cycle}{action_tag} ===")
        _log("====================================================================")
        _sync_campaign_state("running", cycle, resume_phase if resume_phase != "not_started" else "proving", end_cycle)

        pause_file = effective_work_dir / "PAUSE_AUTONOMOUS_LOOP"
        if pause_file.is_file():
            _log(f"Pause file detected. Halting loop before Cycle {cycle}.")
            _sync_campaign_state("paused", cycle, "paused", end_cycle)
            _send_tg(f"⏸️ <b>{problem_label} Prover Paused</b> before Cycle {cycle}.", scope="paused")
            return 0

        cycle_log = logs_dir / f"cycle_{cycle}_{task_slug}_session.log"
        ckpt_file = cycle_log.with_suffix(".ckpt.json")
        passed = bool(c_resume.get("passed", False))
        val_summary = str(c_resume.get("val_summary", ""))
        elapsed = float(c_resume.get("elapsed", 0.0))

        # 1. Prover Phase
        if resume_phase in ("not_started", "prover"):
            write_cycle_state(effective_work_dir, cycle, "prover")
            cycle_mode, mode_source = detect_cycle_mode(effective_work_dir, cycle=cycle, task_file=resolved_task)
            eff_iters, eff_repairs = resolve_cycle_budget(cycle_mode, iterations_per_cycle, repair_attempts)
            if resolved_prover_script is None:
                _log("ERROR: No prover runner script found; pass --prover-script or set PROOF_HARNESS_PROVER_SCRIPT.")
                _sync_campaign_state("failed", cycle, "prover_missing", end_cycle)
                return 2

            cmd = [
                sys.executable,
                str(resolved_prover_script),
                "--task-file",
                str(resolved_task),
                "--output-lean",
                str(main_lean),
                "--mode",
                cycle_mode,
                "--max-iterations",
                str(eff_iters),
                "--repair-attempts",
                str(eff_repairs),
                "--literature",
                "--timeout",
                "3600.0",
                "--log-file",
                str(cycle_log),
            ]
            if not allow_overtime:
                cmd.append("--no-overtime")
            if prover_env_file:
                cmd.extend(["--env-file", prover_env_file])
            if prover_base_url:
                cmd.extend(["--base-url", prover_base_url])
            if prover_api_key:
                cmd.extend(["--api-key", prover_api_key])
            if prover_model:
                cmd.extend(["--model", prover_model])
            if escalation_model:
                cmd.extend(["--escalation-model", escalation_model])
                cmd.extend(["--escalation-base-url", escalation_base_url or "http://127.0.0.1:8091/v1"])
                if escalation_api_key:
                    cmd.extend(["--escalation-api-key", escalation_api_key])
            if skeleton_model:
                cmd.extend(["--skeleton-model", skeleton_model])
                cmd.extend(["--skeleton-base-url", skeleton_base_url or "http://127.0.0.1:8091/v1"])
                if skeleton_api_key:
                    cmd.extend(["--skeleton-api-key", skeleton_api_key])

            mode_tag = f" [MODE={cycle_mode.upper()} via {mode_source}]" if cycle_mode == "wiring" else ""
            if resume_phase == "prover" and ckpt_file.is_file():
                _log(f"Cycle {cycle}: Smart Resume from intra-cycle checkpoint {ckpt_file.name}...")
            _log(
                f"Cycle {cycle}: Launching prover{mode_tag} "
                f"({prover_model or 'env-default'} @ {prover_base_url or 'env-default'}, "
                f"{eff_iters} turns, {eff_repairs} repairs)..."
            )

            start_t = time.time()
            child_env = os.environ.copy()
            child_env.setdefault("OPENBLAS_NUM_THREADS", "4")
            child_env.setdefault("OMP_NUM_THREADS", "4")
            child_env.setdefault("MKL_NUM_THREADS", "4")
            child_env.setdefault("PROVER_REPL_MAX_VA_GB", "16.0")
            try:
                max_rss_kb = int(float(child_env.get("PROVER_MAX_RSS_GB", "12.0")) * 1024 * 1024)
            except ValueError:
                max_rss_kb = 12 * 1024 * 1024

            proc_p = subprocess.Popen(
                cmd,
                cwd=str(resolved_prover_script.parent),
                env=child_env,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
            rss_killed = False
            while proc_p.poll() is None:
                if max_rss_kb > 0:
                    rss_now = _tree_rss_kb(proc_p.pid)
                    if rss_now > max_rss_kb:
                        rss_killed = True
                        _log(
                            f"Cycle {cycle}: UMA SAFETY GUARD — Prover RSS reached "
                            f"{rss_now / (1024 * 1024):.2f} GiB (> {max_rss_kb / (1024 * 1024):.1f} GiB cap). "
                            f"Killing process group {proc_p.pid} immediately!"
                        )
                        try:
                            os.killpg(proc_p.pid, signal.SIGKILL)
                        except OSError:
                            proc_p.kill()
                        break
                time.sleep(2.0)
            try:
                proc_p.wait(timeout=10)
            except Exception:
                pass
            elapsed = time.time() - start_t
            _log(
                f"Cycle {cycle}: Prover process finished in {elapsed:.1f}s with exit code "
                f"{proc_p.returncode}{' (RSS_GUARD_KILLED)' if rss_killed else ''}."
            )

            passed, val_summary = _run_kernel_validation()
            _log(f"Cycle {cycle} Validation Result: {val_summary}")
            write_cycle_state(
                effective_work_dir,
                cycle,
                "aggregation",
                passed=passed,
                val_summary=val_summary,
                elapsed=round(elapsed, 2),
            )
        elif resume_phase == "aggregation":
            _log(f"Cycle {cycle}: Smart Resume at kernel validation & aggregation (skipping finished prover)...")
            if not val_summary:
                passed, val_summary = _run_kernel_validation()
                _log(f"Cycle {cycle} Validation Result: {val_summary}")
        elif resume_phase == "synthesis":
            _log(f"Cycle {cycle}: Smart Resume at strategic synthesis (skipping finished prover & aggregation)...")
            if not val_summary:
                passed, val_summary = _run_kernel_validation()

        if passed:
            _log(f"🎉 SUCCESS! Proof 100% verified by Lean 4 kernel in Cycle {cycle}!")
            if resume_phase != "synthesis":
                _run_aggregation()
            write_cycle_state(
                effective_work_dir, cycle, "done", passed=True, val_summary=val_summary, elapsed=round(elapsed, 2)
            )
            _sync_campaign_state("completed", cycle, "done", end_cycle)
            ms_now = compute_milestone_progress(effective_work_dir, library_file=library_file, problem_label=problem_label)
            _send_tg(
                f"🏆 <b>{problem_label} 100% PROVED IN CYCLE {cycle}!</b>\n"
                f"• <b>Library:</b> {ms_now['verified_decls']} verified declarations\n"
                f"• <b>Runtime:</b> {elapsed:.1f}s",
                scope="target_met",
            )
            return 0

        # 2. Aggregation & Auto Tree-Shake Phase
        if resume_phase != "synthesis":
            prev_ms = compute_milestone_progress(effective_work_dir, library_file=library_file, problem_label=problem_label)
            _sync_campaign_state("running", cycle, "aggregation", end_cycle)
            agg_ok = _run_aggregation()
            after_ms = compute_milestone_progress(effective_work_dir, library_file=library_file, problem_label=problem_label)
            delta_decls = after_ms["verified_decls"] - prev_ms["verified_decls"]
            if agg_ok and _maybe_treeshake(cycle):
                after_ms = compute_milestone_progress(effective_work_dir, library_file=library_file, problem_label=problem_label)
            write_cycle_state(
                effective_work_dir, cycle, "synthesis", passed=False, val_summary=val_summary, elapsed=round(elapsed, 2)
            )
            # Stall monitoring & diversity branching
            try:
                from core_engine.lean_harness_guards import record_cycle_and_check_stall

                stall_info = record_cycle_and_check_stall(
                    effective_work_dir,
                    cycle=cycle,
                    total_decls=after_ms["verified_decls"],
                    delta_decls=delta_decls,
                    validation_summary=val_summary,
                )
                if stall_info.get("is_advisory_stall"):
                    val_summary = f"{val_summary}\n{stall_info.get('advisory_message', '')}"
                consec_zero = int(stall_info.get("consecutive_zero_decls", 0) or 0)
                if consec_zero >= 3:
                    from core_engine.diversity_brancher import run_stall_diversity_branching

                    prob_prompt_txt = ""
                    if resolved_task.is_file():
                        prob_prompt_txt = json.loads(resolved_task.read_text(encoding="utf-8")).get("prompt", "")[:2500]
                    recent_lib_names: List[str] = []
                    if library_file.is_file():
                        recent_lib_names = re.findall(
                            r"^\s*(?:lemma|theorem|def)\s+([A-Za-z0-9_']+)",
                            library_file.read_text(encoding="utf-8", errors="ignore"),
                            flags=re.MULTILINE,
                        )[-15:]
                    div_res = run_stall_diversity_branching(
                        consecutive_zero_decls=consec_zero,
                        problem_summary=prob_prompt_txt or problem_label,
                        validation_summary=val_summary,
                        recent_lemmas=recent_lib_names,
                    )
                    if div_res.triggered and div_res.brief_injection:
                        (logs_dir / f"cycle_{cycle}_diversity_branch.md").write_text(
                            div_res.brief_injection, encoding="utf-8"
                        )
                        val_summary = f"{val_summary}\n{div_res.brief_injection}"
            except Exception as exc:
                _log(f"Warning: stall monitor / diversity branching skipped: {exc}")

        # 3. Strategic Synthesis Phase
        _sync_campaign_state("running", cycle, "synthesis", end_cycle)
        fast_sync = (cycle >= end_cycle) and _is_audit_queued()
        _synthesize_and_update(cycle, val_summary, cycle_log, fast_final_sync=fast_sync)
        write_cycle_state(
            effective_work_dir, cycle, "done", passed=False, val_summary=val_summary, elapsed=round(elapsed, 2)
        )

        if pause_file.is_file():
            _log(f"Pause file detected after synthesis. Halting before Cycle {cycle + 1}.")
            _sync_campaign_state("paused", cycle, "paused", end_cycle)
            return 0

    _log(f"Completed cycles {start_cycle} to {end_cycle}. Final aggregation...")
    _run_aggregation()

    # 4. End-of-Tranche Deep Steering Audit via `core_engine.steering_auditor`
    skip_auto_audit = os.getenv("SKIP_AUTO_TRANCHE_AUDIT", "0").strip().lower() in ("1", "true", "yes")
    if _is_audit_queued() and not skip_auto_audit:
        lookback = max(5, end_cycle - start_cycle + 1)
        audit_model = os.getenv("TRANCHE_AUDIT_MODEL", "gemini-4-neon-xhigh").strip()
        audit_timeout = int(os.getenv("TRANCHE_AUDIT_TIMEOUT", "1200"))
        _sync_campaign_state("running", end_cycle, "tranche_audit", end_cycle)
        _log(
            f"End-of-tranche Deep Steering Audit active — running core_engine.steering_auditor "
            f"(Cycle {end_cycle}, lookback={lookback}, model={audit_model})..."
        )
        try:
            meta = run_steering_audit(
                work_dir=effective_work_dir,
                cycle=end_cycle,
                lookback_cycles=lookback,
                model=audit_model,
                timeout_s=audit_timeout,
                validator_root=vroot,
            )
            _log(
                f"End-of-tranche steering audit finished "
                f"(model={meta.get('model')}, applied_steering={meta.get('applied_steering_update')})."
            )
        except Exception as exc:
            _log(f"WARNING: End-of-tranche steering audit failed: {exc}")

    _sync_campaign_state("completed", end_cycle, "done", end_cycle)
    _log("Batch concluded without complete closure of the target conjecture.")
    return 0


def build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="Proof-Harness Unified Autonomous Campaign Runner.")
    parser.add_argument("--work-dir", type=Path, required=True, help="Campaign working directory.")
    parser.add_argument("--task-file", type=Path, default=None, help="Optional legacy/frontier task JSON path.")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Run deterministic mock mode without calling external LLM APIs.",
    )
    parser.add_argument("--cycles", type=int, default=None, help="Number of cycles to run in this batch.")
    parser.add_argument("--max-cycle", type=int, default=None, help="Stop after reaching this cycle number.")
    parser.add_argument("--iterations-per-cycle", type=int, default=6, help="Prover iterations per cycle (default: 6).")
    parser.add_argument("--repair-attempts", type=int, default=4, help="Prover repair attempts per cycle (default: 4).")
    parser.add_argument("--allow-overtime", action="store_true", default=False, help="Allow +4 overtime turns.")
    parser.add_argument(
        "--prompt-mode",
        choices=["concise", "full"],
        default="concise",
        help="Strategic synthesis prompt mode ('concise' or 'full').",
    )
    parser.add_argument("--prover-env-file", type=str, default=None, help="Optional .env override for prover subprocess.")
    parser.add_argument("--prover-base-url", type=str, default=None, help="Override prover base URL.")
    parser.add_argument("--prover-api-key", type=str, default=None, help="Override prover API key.")
    parser.add_argument("--prover-model", type=str, default=None, help="Override prover model.")
    parser.add_argument("--prover-script", type=Path, default=None, help="Optional prover runner script path.")
    parser.add_argument("--escalation-model", type=str, default=None, help="Optional escalation model for final repair.")
    parser.add_argument("--escalation-base-url", type=str, default=None, help="Base URL for --escalation-model.")
    parser.add_argument("--escalation-api-key", type=str, default=None, help="API key for --escalation-model.")
    parser.add_argument("--skeleton-model", type=str, default=None, help="Optional Turn-1 skeleton model.")
    parser.add_argument("--skeleton-base-url", type=str, default=None, help="Base URL for --skeleton-model.")
    parser.add_argument("--skeleton-api-key", type=str, default=None, help="API key for --skeleton-model.")
    parser.add_argument("--track", type=str, default="", help="Optional isolated track name under tracks/track_<name>.")
    parser.add_argument(
        "--restart-cycle",
        type=int,
        default=None,
        help="Discard incomplete/prior artifacts for this cycle number and restart cleanly.",
    )
    parser.add_argument("--validator-root", type=Path, default=None, help="Optional Lean 4 validator root.")
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_cli_parser()
    args = parser.parse_args(argv)

    if args.dry_run:
        return run_campaign_loop(args.work_dir, dry_run=True)

    use_task_loop = (
        args.task_file is not None
        or args.prover_script is not None
        or args.prover_model is not None
        or args.prover_env_file is not None
        or bool(args.track)
        or args.restart_cycle is not None
        or (
            not (args.work_dir / "campaign.json").is_file()
            and not (args.work_dir / "campaign.yaml").is_file()
            and not (args.work_dir / "campaign.yml").is_file()
            and resolve_task_file(args.work_dir) is not None
        )
    )
    if use_task_loop:
        return run_task_file_loop(
            work_dir=args.work_dir,
            task_file=args.task_file,
            cycles=args.cycles if args.cycles is not None else 10,
            max_cycle=args.max_cycle,
            iterations_per_cycle=args.iterations_per_cycle,
            repair_attempts=args.repair_attempts,
            allow_overtime=args.allow_overtime,
            prompt_mode=args.prompt_mode,
            prover_env_file=args.prover_env_file,
            prover_base_url=args.prover_base_url,
            prover_api_key=args.prover_api_key,
            prover_model=args.prover_model,
            prover_script=args.prover_script,
            escalation_model=args.escalation_model,
            escalation_base_url=args.escalation_base_url,
            escalation_api_key=args.escalation_api_key,
            skeleton_model=args.skeleton_model,
            skeleton_base_url=args.skeleton_base_url,
            skeleton_api_key=args.skeleton_api_key,
            track=args.track,
            restart_cycle=args.restart_cycle,
            validator_root=args.validator_root,
        )
    return run_campaign_loop(args.work_dir, dry_run=False)


if __name__ == "__main__":
    raise SystemExit(main())
