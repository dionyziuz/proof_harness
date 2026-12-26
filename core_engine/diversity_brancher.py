"""Stall-Triggered Diversity Branching (AlphaProof Nexus #4).

When an autonomous proving loop stalls (`consecutive_zero_decls >= 3`), this module
generates 3 diverse high-level proof-route sketches along orthogonal mathematical
paradigms, scores them for novelty and feasibility against prior stalled context
and blocked routes, and formats the winning route for injection into the next
cycle's strategic brief.

Gated by `ENABLE_DIVERSITY_BRANCHING` (default enabled: `"1"`).
Gracefully falls back to deterministic problem-conditioned orthogonal sketches if
the local Qwen OpenAI-compatible endpoint (`http://192.168.4.25:8000/v1`) is
unreachable.
"""

from __future__ import annotations

import json
import os
import re
import urllib.error
import urllib.request
from dataclasses import asdict, dataclass, field
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

DEFAULT_DIVERSITY_BASE_URL = "http://192.168.4.25:8000/v1"
DEFAULT_DIVERSITY_API_KEY = "EMPTY"
DEFAULT_DIVERSITY_MODEL = "default"
DEFAULT_MIN_STALL_CYCLES = 3

_PARADIGMS: Tuple[Tuple[str, str], ...] = (
    (
        "Dual / Representation Pivot",
        "Switch representation (primal <-> dual, Fourier/Mellin/spectral transform, "
        "generating function, or algebraic <-> combinatorial encoding) to bypass the "
        "current pointwise or syntactic wall.",
    ),
    (
        "Averaging / Bulk-vs-Exceptional Relaxation",
        "Replace worst-case pointwise bounds with second-moment, double-counting, "
        "energy/potential averaging, or bulk-vs-exceptional frequency/support splitting "
        "with explicit slack.",
    ),
    (
        "Top-Down Conditional Bridge & Witness Engineering",
        "Isolate the minimal open leaf via a 0-sorry conditional bridge lemma to `target`, "
        "paired with an engineered/symmetry-restricted witness or CRT/block construction "
        "validated first in Python.",
    ),
)

_STOPWORDS = frozenset(
    {
        "the", "and", "for", "that", "with", "from", "this", "into", "over",
        "using", "have", "then", "than", "when", "where", "which", "while",
        "proof", "lemma", "theorem", "route", "sketch", "target", "lean",
        "mathlib", "cycle", "stall", "bound", "bounds", "step", "steps",
    }
)

_FEASIBILITY_POSITIVE_CUES = (
    "bridge", "conditional", "witness", "python", "evolve_value", "rational",
    "second-moment", "double-counting", "cauchy", "fourier", "mellin", "spectral",
    "dual", "crt", "symmetry", "exceptional", "bulk", "slack", "induction",
    "monotone", "compact", "finite", "explicit", "omega", "nlinarith", "positivity",
    "filter", "finset", "sum", "integral", "entropy", "potential", "invariant",
)

_FEASIBILITY_NEGATIVE_CUES = (
    "assume grh", "unproven conjecture", "handwave", "obviously", "trivial",
    "brute force all", "infinite case split", "admit", "axiom",
)
_BARE_SORRY_RE = re.compile(r"(?<!0[\s\-])(?<!zero\s)(?<!no\s)\bsorry\b")


@dataclass
class BranchSketch:
    index: int
    title: str
    paradigm: str
    sketch: str
    novelty_score: float
    feasibility_score: float
    total_score: float
    rationale: str = ""
    source: str = "llm"

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


@dataclass
class DiversityBranchResult:
    triggered: bool
    consecutive_zero_decls: int
    sketches: List[BranchSketch] = field(default_factory=list)
    winner: Optional[BranchSketch] = None
    brief_injection: str = ""
    used_fallback: bool = False
    error: Optional[str] = None

    def to_dict(self) -> Dict[str, Any]:
        return {
            "triggered": self.triggered,
            "consecutive_zero_decls": self.consecutive_zero_decls,
            "sketches": [s.to_dict() for s in self.sketches],
            "winner": self.winner.to_dict() if self.winner else None,
            "brief_injection": self.brief_injection,
            "used_fallback": self.used_fallback,
            "error": self.error,
        }


def is_diversity_branching_enabled() -> bool:
    """Returns True unless `ENABLE_DIVERSITY_BRANCHING` is explicitly disabled."""
    raw = os.environ.get("ENABLE_DIVERSITY_BRANCHING", "1").strip().lower()
    return raw not in {"0", "false", "no", "off"}


def _tokenize(text: str) -> set[str]:
    tokens = re.findall(r"[a-zA-Z_][a-zA-Z0-9_']{2,}", text.lower())
    return {t for t in tokens if t not in _STOPWORDS}


def score_sketch(
    sketch_text: str,
    title: str = "",
    paradigm: str = "",
    prior_context: str = "",
    blocked_routes: Optional[Sequence[str]] = None,
) -> Tuple[float, float, float, str]:
    """Deterministically scores a proof-route sketch for novelty and feasibility.

    Returns `(novelty_score, feasibility_score, total_score, rationale)`.
    All scores are clamped to `[0.0, 1.0]`.
    """
    combined = f"{title} {paradigm} {sketch_text}".strip()
    cand_tokens = _tokenize(combined)
    prior_tokens = _tokenize(prior_context)

    if not cand_tokens:
        return 0.0, 0.0, 0.0, "Empty sketch."

    # 1. Novelty: fraction of candidate mathematical terms not already saturating prior_context.
    if prior_tokens:
        overlap = len(cand_tokens & prior_tokens) / max(1, len(cand_tokens))
        novelty = max(0.0, min(1.0, 1.0 - 0.85 * overlap))
    else:
        novelty = 0.75

    # Penalize direct overlap with explicitly blocked routes.
    blocked_hits = 0
    for route in blocked_routes or ():
        r_tokens = _tokenize(route)
        if not r_tokens:
            continue
        r_overlap = len(cand_tokens & r_tokens) / max(1, len(r_tokens))
        if r_overlap >= 0.45:
            blocked_hits += 1
            novelty = max(0.0, novelty - 0.30)

    # 2. Feasibility: concrete structure, actionable Lean/Mathlib cues, reasonable length.
    lower = combined.lower()
    pos_hits = sum(1 for cue in _FEASIBILITY_POSITIVE_CUES if cue in lower)
    neg_hits = sum(1 for cue in _FEASIBILITY_NEGATIVE_CUES if cue in lower)
    if _BARE_SORRY_RE.search(lower):
        neg_hits += 1

    length_bonus = 0.20 if 120 <= len(sketch_text.strip()) <= 2000 else (0.10 if len(sketch_text.strip()) >= 60 else 0.0)
    structure_bonus = 0.15 if ("\n" in sketch_text or "1." in sketch_text or "-" in sketch_text) else 0.05
    cue_score = min(0.55, 0.11 * pos_hits)
    penalty = 0.25 * neg_hits

    feasibility = max(0.0, min(1.0, 0.20 + length_bonus + structure_bonus + cue_score - penalty))
    total = max(0.0, min(1.0, 0.55 * novelty + 0.45 * feasibility))

    rationale = (
        f"novelty={novelty:.2f} (blocked_hits={blocked_hits}), "
        f"feasibility={feasibility:.2f} (concrete_cues={pos_hits}, red_flags={neg_hits})"
    )
    return round(novelty, 4), round(feasibility, 4), round(total, 4), rationale


def _query_openai_compat(
    base_url: str,
    api_key: str,
    model: str,
    system_prompt: str,
    user_prompt: str,
    timeout: float = 45.0,
    temperature: float = 0.85,
) -> Optional[str]:
    """Lightweight OpenAI-compatible chat completion call via urllib (zero extra deps)."""
    url = f"{base_url.rstrip('/')}/chat/completions"
    payload = {
        "model": model,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "temperature": temperature,
        "max_tokens": 1200,
    }
    headers = {
        "Content-Type": "application/json",
        "Authorization": f"Bearer {api_key}",
    }
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers=headers,
        method="POST",
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
        data = json.loads(raw)
        choices = data.get("choices") or []
        if not choices:
            return None
        msg = choices[0].get("message") or {}
        content = (msg.get("content") or "").strip()
        return content or None
    except (urllib.error.URLError, TimeoutError, OSError, ValueError, KeyError):
        return None


def _parse_llm_branches(raw_text: str) -> List[Tuple[str, str, str]]:
    """Extracts `(title, paradigm, sketch)` triples from JSON or markdown LLM output."""
    text = raw_text.strip()
    # Try JSON array / object extraction first.
    json_match = re.search(r"```(?:json)?\s*(\[.*?\]|\{.*?\})\s*```", text, flags=re.DOTALL)
    json_candidate = json_match.group(1) if json_match else text
    try:
        parsed = json.loads(json_candidate)
        items = parsed.get("branches") if isinstance(parsed, dict) else parsed
        if isinstance(items, list):
            out: List[Tuple[str, str, str]] = []
            for idx, item in enumerate(items[:3]):
                if not isinstance(item, dict):
                    continue
                default_paradigm = _PARADIGMS[idx % len(_PARADIGMS)][0]
                title = str(item.get("title") or f"Branch {idx + 1}").strip()
                paradigm = str(item.get("paradigm") or default_paradigm).strip()
                sketch = str(item.get("sketch") or item.get("plan") or "").strip()
                if sketch:
                    out.append((title, paradigm, sketch))
            if out:
                return out
    except Exception:
        pass

    # Fallback: parse numbered / heading sections `BRANCH 1:` or `### 1.`
    sections = re.split(r"(?im)^(?:#{1,3}\s*|(?:\*\*)?)?(?:branch|route)\s*[123]\s*[:.\-]\s*", text)
    parsed_sections: List[Tuple[str, str, str]] = []
    for idx, sec in enumerate(sections[1:4]):
        lines = [ln.strip() for ln in sec.strip().splitlines() if ln.strip()]
        if not lines:
            continue
        title = re.sub(r"\*+$", "", lines[0]).strip() or f"Branch {idx + 1}"
        body = "\n".join(lines[1:]).strip() if len(lines) > 1 else lines[0]
        paradigm = _PARADIGMS[idx % len(_PARADIGMS)][0]
        parsed_sections.append((title, paradigm, body))
    return parsed_sections


def _build_fallback_sketches(
    problem_summary: str,
    validation_summary: str,
    recent_lemmas: Optional[Sequence[str]] = None,
) -> List[Tuple[str, str, str]]:
    """Deterministic orthogonal route sketches used when the local LLM is unreachable."""
    prob_hint = re.sub(r"\s+", " ", problem_summary).strip()[:220] or "the target theorem"
    err_hint = re.sub(r"\s+", " ", validation_summary).strip()[:180] or "recent zero-decl stall"
    lemma_hint = ", ".join(list(recent_lemmas or [])[:5]) or "existing verified helpers"

    return [
        (
            "Dual / Spectral Representation Pivot",
            _PARADIGMS[0][0],
            (
                f"1. Pivot away from the stalled direct route ({err_hint}) on {prob_hint}.\n"
                f"2. Recast the core inequality via a dual/Fourier/generating-function or algebraic change of variables.\n"
                f"3. Reuse {lemma_hint} only as leaf inputs; state one clean explicit transfer lemma (`0 sorry`) "
                f"and verify numerical constants via `evolve_value(...)` in Python before Lean formalization."
            ),
        ),
        (
            "Averaging & Bulk-vs-Exceptional Splitting",
            _PARADIGMS[1][0],
            (
                f"1. Replace pointwise worst-case estimates behind ({err_hint}) with a second-moment or double-counting average.\n"
                f"2. Partition the domain/frequencies into a small exceptional set and a cancelling bulk regime with explicit rational slack.\n"
                f"3. Bank two <=35-line `0 sorry` Finset/sum helper lemmas first, then wire them into a conditional bridge."
            ),
        ),
        (
            "Top-Down Conditional Bridge & Symmetry Witness",
            _PARADIGMS[2][0],
            (
                f"1. Write a `0 sorry` top-down conditional bridge lemma proving `target` from a single minimal open leaf proposition.\n"
                f"2. Engineer a symmetry-restricted or block/CRT witness in Python (`evolve_value` for thresholds/exponents) "
                f"to confirm all hypotheses are simultaneously satisfiable.\n"
                f"3. Shrink the open leaf in <=30-line atomic lemmas via `verify_lemma` / `search_replace`."
            ),
        ),
    ]


def generate_diverse_sketches(
    problem_summary: str,
    validation_summary: str = "",
    recent_lemmas: Optional[Sequence[str]] = None,
    blocked_routes: Optional[Sequence[str]] = None,
    num_branches: int = 3,
    base_url: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    timeout: float = 45.0,
    llm_caller: Optional[Callable[[str, str], Optional[str]]] = None,
) -> Tuple[List[BranchSketch], bool, Optional[str]]:
    """Generates and scores 3 diverse proof-route sketches (LLM with graceful fallback)."""
    resolved_url = (
        base_url
        or os.environ.get("DIVERSITY_BRANCH_BASE_URL", "").strip()
        or DEFAULT_DIVERSITY_BASE_URL
    )
    resolved_key = (
        api_key
        or os.environ.get("DIVERSITY_BRANCH_API_KEY", "").strip()
        or os.environ.get("LOCAL_QWEN_API_KEY", "").strip()
        or os.environ.get("PRIME_MATH_API_KEY", "").strip()
        or DEFAULT_DIVERSITY_API_KEY
    )
    resolved_model = (
        model
        or os.environ.get("DIVERSITY_BRANCH_MODEL", "").strip()
        or DEFAULT_DIVERSITY_MODEL
    )

    paradigm_spec = "\n".join(
        f"- Branch {i + 1} ({name}): {desc}"
        for i, (name, desc) in enumerate(_PARADIGMS[: max(1, num_branches)])
    )
    system_prompt = (
        "You are an AlphaProof Nexus Diversity Brancher for Lean 4 theorem proving. "
        "The prover has stalled for >= 3 cycles with 0 new verified declarations. "
        "Return ONLY valid JSON: {\"branches\": [{\"title\": ..., \"paradigm\": ..., \"sketch\": ...}, ...]} "
        "containing exactly 3 genuinely orthogonal, concrete, Lean-4-feasible proof-route sketches. "
        "Each sketch must be 3-5 concise bullets naming concrete intermediate lemmas and avoiding blocked routes."
    )
    lemmas_str = ", ".join(list(recent_lemmas or [])[:15]) or "(none)"
    blocked_str = "\n".join(f"- {b}" for b in (blocked_routes or [])[:10]) or "(none)"
    user_prompt = (
        f"=== PROBLEM SUMMARY ===\n{problem_summary[:2500]}\n\n"
        f"=== RECENT STALL DIAGNOSTIC ===\n{validation_summary[:1500]}\n\n"
        f"=== RECENT VERIFIED LEMMAS ===\n{lemmas_str}\n\n"
        f"=== BLOCKED / STALLED ROUTES (DO NOT REPEAT) ===\n{blocked_str}\n\n"
        f"=== REQUIRED 3 ORTHOGONAL PARADIGMS ===\n{paradigm_spec}\n"
    )

    raw_response: Optional[str] = None
    err_msg: Optional[str] = None
    used_fallback = False

    try:
        if llm_caller is not None:
            raw_response = llm_caller(system_prompt, user_prompt)
        else:
            raw_response = _query_openai_compat(
                base_url=resolved_url,
                api_key=resolved_key,
                model=resolved_model,
                system_prompt=system_prompt,
                user_prompt=user_prompt,
                timeout=timeout,
            )
    except Exception as exc:
        err_msg = str(exc)
        raw_response = None

    raw_triples = _parse_llm_branches(raw_response) if raw_response else []
    if len(raw_triples) < num_branches:
        used_fallback = True
        if not err_msg and not raw_response:
            err_msg = f"Local diversity LLM unreachable at {resolved_url}; used deterministic fallback."
        fallback_triples = _build_fallback_sketches(
            problem_summary=problem_summary,
            validation_summary=validation_summary,
            recent_lemmas=recent_lemmas,
        )
        # Keep any valid parsed LLM branches and top up to `num_branches`.
        needed = num_branches - len(raw_triples)
        raw_triples = list(raw_triples) + fallback_triples[:needed]

    prior_context = f"{problem_summary[:1200]}\n{validation_summary[:1200]}"
    sketches: List[BranchSketch] = []
    for idx, (title, paradigm, sketch) in enumerate(raw_triples[:num_branches], start=1):
        nov, feas, tot, rationale = score_sketch(
            sketch_text=sketch,
            title=title,
            paradigm=paradigm,
            prior_context=prior_context,
            blocked_routes=blocked_routes,
        )
        src = "fallback" if (used_fallback and idx > (num_branches - (num_branches - len(sketches)) if not raw_response else 0)) else "llm"
        if not raw_response:
            src = "fallback"
        sketches.append(
            BranchSketch(
                index=idx,
                title=title,
                paradigm=paradigm,
                sketch=sketch,
                novelty_score=nov,
                feasibility_score=feas,
                total_score=tot,
                rationale=rationale,
                source=src,
            )
        )

    sketches.sort(key=lambda s: (-s.total_score, -s.novelty_score, s.index))
    return sketches, used_fallback, err_msg


def format_winning_branch_brief(result: DiversityBranchResult) -> str:
    """Formats the winning diversity branch for injection into the next strategic brief."""
    if not result.triggered or result.winner is None:
        return ""
    w = result.winner
    runners_up = [s for s in result.sketches if s.index != w.index]
    runner_lines = "\n".join(
        f"  - Runner-up ({s.paradigm}): **{s.title}** "
        f"[score={s.total_score:.2f} | nov={s.novelty_score:.2f}, feas={s.feasibility_score:.2f}]"
        for s in runners_up
    )
    mode_note = "deterministic fallback (local Qwen unreachable)" if result.used_fallback else "local Qwen diversity ensemble"
    return (
        "\n=== STALL-TRIGGERED DIVERSITY BRANCHING (AlphaProof Nexus #4) ===\n"
        f"Trigger: `consecutive_zero_decls={result.consecutive_zero_decls}` (>= 3) | Source: {mode_note}\n"
        f"WINNING PROOF ROUTE: **{w.title}** ({w.paradigm})\n"
        f"Score: total={w.total_score:.2f} (novelty={w.novelty_score:.2f}, feasibility={w.feasibility_score:.2f}) — {w.rationale}\n"
        f"Actionable Route Sketch:\n{w.sketch}\n"
        + (f"Discarded Alternatives:\n{runner_lines}\n" if runner_lines else "")
        + "DIRECTIVE FOR NEXT STRATEGIC BRIEF: Adopt the WINNING PROOF ROUTE above in Section 4 "
        "to break the zero-declaration stall; do NOT repeat the stalled tactics from the last 3 cycles.\n"
        "=== END DIVERSITY BRANCHING ===\n"
    )


def run_stall_diversity_branching(
    consecutive_zero_decls: int,
    problem_summary: str,
    validation_summary: str = "",
    recent_lemmas: Optional[Sequence[str]] = None,
    blocked_routes: Optional[Sequence[str]] = None,
    min_stall_cycles: int = DEFAULT_MIN_STALL_CYCLES,
    base_url: Optional[str] = None,
    api_key: Optional[str] = None,
    model: Optional[str] = None,
    timeout: float = 45.0,
    llm_caller: Optional[Callable[[str, str], Optional[str]]] = None,
    force_enable: Optional[bool] = None,
) -> DiversityBranchResult:
    """Main entry point: triggers diversity branching when `consecutive_zero_decls >= min_stall_cycles`."""
    enabled = is_diversity_branching_enabled() if force_enable is None else bool(force_enable)
    if not enabled or consecutive_zero_decls < min_stall_cycles:
        return DiversityBranchResult(
            triggered=False,
            consecutive_zero_decls=consecutive_zero_decls,
        )

    sketches, used_fallback, err_msg = generate_diverse_sketches(
        problem_summary=problem_summary,
        validation_summary=validation_summary,
        recent_lemmas=recent_lemmas,
        blocked_routes=blocked_routes,
        num_branches=3,
        base_url=base_url,
        api_key=api_key,
        model=model,
        timeout=timeout,
        llm_caller=llm_caller,
    )
    winner = sketches[0] if sketches else None
    result = DiversityBranchResult(
        triggered=True,
        consecutive_zero_decls=consecutive_zero_decls,
        sketches=sketches,
        winner=winner,
        used_fallback=used_fallback,
        error=err_msg,
    )
    result.brief_injection = format_winning_branch_brief(result)
    return result
