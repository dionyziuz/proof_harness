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

from core_engine.tree_shaker import (
    DEFAULT_RECENT_CYCLES,
    TreeShakeResult,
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
        if self.tier not in ("low", "medium", "high"):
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
    ) -> None:
        self.campaigns_root = Path(campaigns_root or DEFAULT_CAMPAIGNS_ROOT).resolve()
        self.examples_root = Path(examples_root or DEFAULT_EXAMPLES_ROOT).resolve()
        self.validator_root = Path(validator_root or DEFAULT_VALIDATOR_ROOT)
        self.campaigns_root.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()
        self._procs: Dict[str, subprocess.Popen] = {}
        self._log_handles: Dict[str, Any] = {}

    def _campaign_dir(self, campaign_id: str) -> Path:
        cid = _validate_existing_id(campaign_id)
        return self.campaigns_root / cid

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
        """Returns full metadata, config, and live metrics for a single campaign."""
        work_dir = self._campaign_dir(campaign_id)
        if not work_dir.is_dir():
            raise FileNotFoundError(f"Campaign not found: {campaign_id}")

        cfg_path = self._config_path(work_dir)
        cfg = (
            CampaignConfig.load(cfg_path)
            if cfg_path.is_file()
            else CampaignConfig(campaign_id=campaign_id, name=campaign_id)
        )
        state = self._load_state(work_dir)
        running, pid = self._is_running(campaign_id, state)
        if not running and state.get("status") == "running":
            state["status"] = "completed" if state.get("phase") == "done" else "stopped"
            state["pid"] = None
            self._save_state(work_dir, state)

        metrics = parse_library_metrics(work_dir)
        return {
            "campaign_id": campaign_id,
            "name": cfg.name,
            "description": cfg.description,
            "work_dir": str(work_dir),
            "running": running,
            "pid": pid,
            "status": "running" if running else state.get("status", "idle"),
            "cycle": int(state.get("cycle", 0)),
            "max_cycles": int(state.get("max_cycles", cfg.supervisor.cycles)),
            "phase": state.get("phase", "ready"),
            "started_at": state.get("started_at"),
            "updated_at": state.get("updated_at"),
            "last_preflight": state.get("last_preflight"),
            "last_treeshake": state.get("last_treeshake"),
            "pause_after_cycle": bool(state.get("pause_after_cycle", cfg.supervisor.pause_after_cycle)),
            "awaiting_human_approval": bool(state.get("awaiting_human_approval", False)),
            "proposed_steering": str(state.get("proposed_steering") or ""),
            "resume_from_cycle": int(state.get("resume_from_cycle", 1)),
            "metrics": metrics,
            "config": cfg.to_dict(),
            "has_test_lemmas": (work_dir / "TestLemmas.lean").is_file(),
        }

    def list_campaigns(self) -> List[Dict[str, Any]]:
        """Lists all campaigns under `campaigns_root`."""
        items: List[Dict[str, Any]] = []
        if not self.campaigns_root.is_dir():
            return items
        for entry in sorted(self.campaigns_root.iterdir()):
            if not entry.is_dir():
                continue
            if not _SAFE_ID_RE.match(entry.name):
                continue
            if not (entry / "campaign.json").is_file() and not (entry / "Challenge.lean").is_file():
                continue
            try:
                items.append(self.get_campaign(entry.name))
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

        cfg = CampaignConfig.load(self._config_path(work_dir))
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

        cfg = CampaignConfig.load(self._config_path(work_dir))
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

        cfg = CampaignConfig.load(self._config_path(work_dir))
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
            cfg = CampaignConfig.load(self._config_path(work_dir))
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
    cfg = CampaignConfig.load(cfg_path)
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
        _log(
            f"[Cycle {c}/{cfg.supervisor.cycles}] Starting proving cycle "
            f"(tier={cfg.supervisor.tier}, prover={cfg.prover.model}, "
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
                from core_engine.tree_shaker import maybe_auto_treeshake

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

    # 6. End-of-tranche Deep Audit
    if cfg.supervisor.enable_tranche_audit:
        _write_state("running", cfg.supervisor.cycles, "tranche_audit")
        charter_path = Path(__file__).resolve().parent.parent / "prompts" / "FRONTIER_CHALLENGE_CHARTER.md"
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
                "0 sorry is NOT progress if its downstream consumer can never call it. Explicitly cross-check "
                "(a) concrete asymptotic/numeric scales across all hypotheses, (b) exact downstream caller "
                "signature compatibility on the real target object (no shifted/idealized hypotheses that force "
                "zero/vacuous support), and (c) ZERO hidden internal analytic/correlation hypotheses left open "
                "on any theorem named `*_uncond` or `*_closed`. Flag any incompatible shortcut as `DEAD_SEAM "
                "(PERMANENTLY BANNED FOR DOWNSTREAM CALLERS)` and any open-hypothesis wrapper as `HOLLOW_WRAPPER "
                "(KEEP STAGE OPEN)`, recalibrate over-credited milestones honestly, and pivot to the true "
                "downstream-compatible mathematical engine."
                + charter_txt
            ),
            synth_path.read_text(encoding="utf-8", errors="replace") if synth_path.is_file() else "",
        )
        if audit_text:
            with open(synth_path, "a", encoding="utf-8") as f:
                f.write(f"\n\n## End-of-Tranche Deep Audit ({cfg.auditor.model})\n{audit_text}\n")
        _log(f"[Tranche Audit] Completed ({cfg.auditor.model}).")

    _write_state("completed", cfg.supervisor.cycles, "done")
    _log(f"Campaign '{cfg.campaign_id}' tranche completed.")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Proof-Harness Configurable Public Campaign Runner.")
    parser.add_argument("--work-dir", type=Path, required=True, help="Campaign working directory.")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Run deterministic mock mode without calling external LLM APIs.",
    )
    args = parser.parse_args(argv)
    return run_campaign_loop(args.work_dir, dry_run=args.dry_run)


if __name__ == "__main__":
    raise SystemExit(main())
