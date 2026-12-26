"""EVOLVE-VALUE Co-Discovery Engine (AlphaProof Nexus #2).

Provides `evolve_value(...)` inside the prover's Python REPL namespace so provers
can numerically search, tighten, and verify numeric constants, exponents, noise
thresholds, and sieve parameters BEFORE committing a constant into Lean 4.

Features:
- 1D scalar search (`bounds=(low, high)`) with grid + bisection boundary tightening
  + adaptive local evolutionary refinement.
- Multi-parameter dict search (`bounds={"alpha": (0.1, 0.9), "c": (1.0, 10.0)}`)
  with stratified sampling + `(mu + lambda)` adaptive evolutionary refinement.
- Optional hard `predicate(x) -> bool` feasibility constraint (fail-closed on exceptions).
- Automatic clean rational snapping (`Fraction.limit_denominator`) with predicate
  re-verification and ready-to-paste Lean 4 literal generation (`lean_literal`).
"""

from __future__ import annotations

import math
import random
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple, Union

Bounds1D = Tuple[float, float]
BoundsMulti = Dict[str, Bounds1D]


@dataclass
class EvolveValueResult:
    success: bool
    best_value: Any
    best_rational: Optional[Any]
    lean_literal: str
    best_score: float
    feasible_count: int
    evaluations: int
    direction: str = "minimize"
    history: List[Dict[str, Any]] = field(default_factory=list)
    summary: str = ""

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def to_lean_rational(
    val: float,
    max_denominator: int = 1000,
    lean_type: str = "ℝ",
    integer: bool = False,
) -> Tuple[Fraction, str]:
    """Converts a float into a clean `Fraction` and a ready-to-paste Lean 4 literal."""
    if integer:
        iv = int(round(val))
        frac = Fraction(iv, 1)
        if lean_type in {"ℕ", "Nat"}:
            return frac, f"({max(0, iv)} : ℕ)"
        if lean_type in {"ℤ", "Int"}:
            return frac, f"({iv} : ℤ)"
        return frac, f"({iv} : {lean_type})"

    frac = Fraction(val).limit_denominator(max(1, int(max_denominator)))
    p, q = frac.numerator, frac.denominator
    if q == 1:
        return frac, f"({p} : {lean_type})"
    return frac, f"(({p} : {lean_type}) / {q})"


def _is_better(score: float, best_score: float, direction: str) -> bool:
    if direction == "maximize":
        return score > best_score
    return score < best_score


def _safe_eval(
    x: Any,
    objective: Callable[[Any], float],
    predicate: Optional[Callable[[Any], bool]],
) -> Tuple[bool, Optional[float]]:
    """Fail-closed evaluation of `(predicate(x), objective(x))`."""
    try:
        if predicate is not None and not bool(predicate(x)):
            return False, None
        val = float(objective(x))
        if not math.isfinite(val):
            return False, None
        return True, val
    except Exception:
        return False, None


def _snap_1d_rational(
    best_x: float,
    lo: float,
    hi: float,
    objective: Callable[[Any], float],
    predicate: Optional[Callable[[Any], bool]],
    max_denominator: int,
    lean_type: str,
    integer: bool,
) -> Tuple[float, Fraction, str, Optional[float]]:
    """Snaps a 1D float to the cleanest rational in `[lo, hi]` that still passes `predicate`."""
    if integer:
        cand_int = max(int(math.ceil(lo)), min(int(math.floor(hi)), int(round(best_x))))
        ok, sc = _safe_eval(cand_int, objective, predicate)
        if ok:
            frac, lit = to_lean_rational(cand_int, max_denominator=1, lean_type=lean_type, integer=True)
            return float(cand_int), frac, lit, sc

    denoms = sorted({d for d in (10, 20, 50, 100, 250, max_denominator) if 1 <= d <= max_denominator})
    if not denoms:
        denoms = [max(1, max_denominator)]

    for d in denoms:
        frac = Fraction(best_x).limit_denominator(d)
        cand = float(frac)
        if cand < lo - 1e-12 or cand > hi + 1e-12:
            continue
        ok, sc = _safe_eval(cand, objective, predicate)
        if ok:
            _, lit = to_lean_rational(cand, max_denominator=d, lean_type=lean_type, integer=False)
            return cand, frac, lit, sc

    frac, lit = to_lean_rational(best_x, max_denominator=max_denominator, lean_type=lean_type, integer=integer)
    return best_x, frac, lit, None


def _evolve_1d(
    objective: Callable[[float], float],
    bounds: Bounds1D,
    predicate: Optional[Callable[[float], bool]],
    direction: str,
    max_evals: int,
    max_denominator: int,
    lean_type: str,
    integer: bool,
    seed: int,
    initial: Optional[float],
) -> EvolveValueResult:
    lo, hi = float(bounds[0]), float(bounds[1])
    if lo > hi:
        lo, hi = hi, lo
    rng = random.Random(seed)

    evaluated: List[Tuple[float, bool, Optional[float]]] = []
    feasible: List[Tuple[float, float]] = []
    evals = 0

    def _try(x: float) -> Tuple[bool, Optional[float]]:
        nonlocal evals
        if evals >= max_evals:
            return False, None
        x_clamped = max(lo, min(hi, float(round(x)) if integer else float(x)))
        evals += 1
        ok, sc = _safe_eval(int(x_clamped) if integer else x_clamped, objective, predicate)
        evaluated.append((x_clamped, ok, sc))
        if ok and sc is not None:
            feasible.append((x_clamped, sc))
        return ok, sc

    # Phase 1: Coarse grid (linear + log-spaced when spanning orders of magnitude)
    grid_n = min(max(12, max_evals // 4), 40)
    if integer and (hi - lo + 1) <= max_evals:
        for iv in range(int(math.ceil(lo)), int(math.floor(hi)) + 1):
            _try(float(iv))
    else:
        if initial is not None:
            _try(float(initial))
        for i in range(grid_n):
            frac = i / max(1, grid_n - 1)
            _try(lo + frac * (hi - lo))
        if lo > 0 and hi / lo >= 20.0 and evals < max_evals:
            log_n = min(12, max_evals - evals)
            log_lo, log_hi = math.log(lo), math.log(hi)
            for i in range(log_n):
                frac = i / max(1, log_n - 1)
                _try(math.exp(log_lo + frac * (log_hi - log_lo)))

    # Phase 2: Boundary bisection if predicate separates feasible/infeasible regions
    if predicate is not None and feasible and evals < max_evals:
        evaluated_sorted = sorted(evaluated, key=lambda t: t[0])
        brackets: List[Tuple[float, float, bool]] = []
        for (x1, ok1, _), (x2, ok2, _) in zip(evaluated_sorted, evaluated_sorted[1:]):
            if ok1 != ok2:
                brackets.append((x1, x2, ok1))
        for x_a, x_b, a_ok in brackets[:2]:
            steps = min(18, max(0, (max_evals - evals) // 2))
            for _ in range(steps):
                mid = 0.5 * (x_a + x_b)
                if integer and abs(x_b - x_a) <= 1.0:
                    break
                ok_m, _ = _try(mid)
                if ok_m == a_ok:
                    x_a = mid
                else:
                    x_b = mid

    # Phase 3: Adaptive local evolutionary refinement around top feasible elites
    span = max(hi - lo, 1e-12)
    sigma = span * 0.15
    while evals < max_evals and feasible:
        feasible.sort(key=lambda t: t[1], reverse=(direction == "maximize"))
        elites = feasible[:3]
        improved = False
        best_before = elites[0][1]
        batch = min(8, max_evals - evals)
        for j in range(batch):
            parent_x = elites[j % len(elites)][0]
            step = rng.gauss(0.0, sigma)
            ok, sc = _try(parent_x + step)
            if ok and sc is not None and _is_better(sc, best_before, direction):
                improved = True
                best_before = sc
        sigma *= 0.65 if not improved else 0.85
        if sigma < 1e-12 * max(1.0, abs(hi)):
            break

    # Random exploration fallback if no feasible point found yet
    while evals < max_evals and not feasible:
        _try(rng.uniform(lo, hi))

    if not feasible:
        return EvolveValueResult(
            success=False,
            best_value=None,
            best_rational=None,
            lean_literal="",
            best_score=float("inf") if direction == "minimize" else float("-inf"),
            feasible_count=0,
            evaluations=evals,
            direction=direction,
            history=[],
            summary=f"No feasible value found in [{lo}, {hi}] after {evals} evaluations.",
        )

    feasible.sort(key=lambda t: t[1], reverse=(direction == "maximize"))
    raw_best_x, raw_best_score = feasible[0]
    snapped_x, frac, lit, snap_score = _snap_1d_rational(
        best_x=raw_best_x,
        lo=lo,
        hi=hi,
        objective=objective,
        predicate=predicate,
        max_denominator=max_denominator,
        lean_type=lean_type,
        integer=integer,
    )
    final_val: Any = int(round(snapped_x)) if integer else snapped_x
    final_score = snap_score if snap_score is not None else raw_best_score
    top_hist = [
        {"value": (int(round(x)) if integer else round(x, 8)), "score": round(sc, 8)}
        for x, sc in feasible[:5]
    ]
    summary = (
        f"evolve_value ({direction}): best={final_val} (rational={frac}, lean=`{lit}`), "
        f"score={final_score:.6g}, feasible={len(feasible)}/{evals}"
    )
    return EvolveValueResult(
        success=True,
        best_value=final_val,
        best_rational=str(frac),
        lean_literal=lit,
        best_score=final_score,
        feasible_count=len(feasible),
        evaluations=evals,
        direction=direction,
        history=top_hist,
        summary=summary,
    )


def _evolve_multi(
    objective: Callable[[Dict[str, float]], float],
    bounds: BoundsMulti,
    predicate: Optional[Callable[[Dict[str, float]], bool]],
    direction: str,
    max_evals: int,
    max_denominator: int,
    lean_type: str,
    integer: bool,
    seed: int,
    initial: Optional[Dict[str, float]],
) -> EvolveValueResult:
    keys = list(bounds.keys())
    norm_bounds: Dict[str, Bounds1D] = {}
    for k, (a, b) in bounds.items():
        lo, hi = float(a), float(b)
        norm_bounds[k] = (lo, hi) if lo <= hi else (hi, lo)

    rng = random.Random(seed)
    feasible: List[Tuple[Dict[str, Any], float]] = []
    evals = 0

    def _clamp_dict(d: Dict[str, float]) -> Dict[str, Any]:
        out: Dict[str, Any] = {}
        for k in keys:
            lo, hi = norm_bounds[k]
            v = max(lo, min(hi, float(d[k])))
            out[k] = int(round(v)) if integer else v
        return out

    def _try(d: Dict[str, float]) -> Tuple[bool, Optional[float]]:
        nonlocal evals
        if evals >= max_evals:
            return False, None
        cand = _clamp_dict(d)
        evals += 1
        ok, sc = _safe_eval(cand, objective, predicate)
        if ok and sc is not None:
            feasible.append((cand, sc))
        return ok, sc

    if initial is not None:
        _try(initial)

    # Phase 1: Stratified Latin-hypercube sampling
    init_n = min(max(16, max_evals // 3), max_evals - evals)
    if init_n > 0:
        strata: Dict[str, List[int]] = {}
        for k in keys:
            perm = list(range(init_n))
            rng.shuffle(perm)
            strata[k] = perm
        for i in range(init_n):
            sample = {}
            for k in keys:
                lo, hi = norm_bounds[k]
                u = (strata[k][i] + rng.random()) / init_n
                sample[k] = lo + u * (hi - lo)
            _try(sample)

    # Phase 2: Adaptive (mu + lambda) evolutionary refinement
    sigmas = {k: max(norm_bounds[k][1] - norm_bounds[k][0], 1e-12) * 0.20 for k in keys}
    while evals < max_evals and feasible:
        feasible.sort(key=lambda t: t[1], reverse=(direction == "maximize"))
        elites = feasible[:4]
        best_before = elites[0][1]
        improved = False
        batch = min(10, max_evals - evals)
        for j in range(batch):
            parent = elites[j % len(elites)][0]
            child = {k: float(parent[k]) + rng.gauss(0.0, sigmas[k]) for k in keys}
            ok, sc = _try(child)
            if ok and sc is not None and _is_better(sc, best_before, direction):
                improved = True
                best_before = sc
        scale = 0.85 if improved else 0.65
        for k in keys:
            sigmas[k] *= scale

    while evals < max_evals and not feasible:
        _try({k: rng.uniform(*norm_bounds[k]) for k in keys})

    if not feasible:
        return EvolveValueResult(
            success=False,
            best_value=None,
            best_rational=None,
            lean_literal="",
            best_score=float("inf") if direction == "minimize" else float("-inf"),
            feasible_count=0,
            evaluations=evals,
            direction=direction,
            history=[],
            summary=f"No feasible parameter vector found after {evals} evaluations.",
        )

    feasible.sort(key=lambda t: t[1], reverse=(direction == "maximize"))
    best_vec, best_score = feasible[0]

    # Snap coordinates to clean rationals if joint predicate still holds.
    snapped_vec = dict(best_vec)
    snapped_rats: Dict[str, str] = {}
    snapped_lits: Dict[str, str] = {}
    for d in (10, 20, 50, 100, max_denominator):
        if d > max_denominator:
            continue
        cand_vec: Dict[str, Any] = {}
        cand_rats: Dict[str, str] = {}
        cand_lits: Dict[str, str] = {}
        for k in keys:
            frac, lit = to_lean_rational(
                float(best_vec[k]),
                max_denominator=d,
                lean_type=lean_type,
                integer=integer,
            )
            cand_vec[k] = int(frac) if integer else float(frac)
            cand_rats[k] = str(frac)
            cand_lits[k] = lit
        ok, sc = _safe_eval(cand_vec, objective, predicate)
        if ok and sc is not None:
            snapped_vec = cand_vec
            snapped_rats = cand_rats
            snapped_lits = cand_lits
            best_score = sc
            break

    if not snapped_rats:
        for k in keys:
            frac, lit = to_lean_rational(
                float(best_vec[k]),
                max_denominator=max_denominator,
                lean_type=lean_type,
                integer=integer,
            )
            snapped_rats[k] = str(frac)
            snapped_lits[k] = lit

    lean_literal = ", ".join(f"{k} := {snapped_lits[k]}" for k in keys)
    top_hist = [
        {"value": vec, "score": round(sc, 8)}
        for vec, sc in feasible[:5]
    ]
    summary = (
        f"evolve_value ({direction}): best={snapped_rats} (lean: {lean_literal}), "
        f"score={best_score:.6g}, feasible={len(feasible)}/{evals}"
    )
    return EvolveValueResult(
        success=True,
        best_value=snapped_vec,
        best_rational=snapped_rats,
        lean_literal=lean_literal,
        best_score=best_score,
        feasible_count=len(feasible),
        evaluations=evals,
        direction=direction,
        history=top_hist,
        summary=summary,
    )


def evolve_value(
    objective: Callable[[Any], float],
    bounds: Union[Bounds1D, BoundsMulti],
    predicate: Optional[Callable[[Any], bool]] = None,
    direction: str = "minimize",
    max_evals: int = 250,
    max_denominator: int = 1000,
    lean_type: str = "ℝ",
    integer: bool = False,
    seed: int = 42,
    initial: Optional[Any] = None,
) -> EvolveValueResult:
    """Searches and tightens numeric constants/exponents for Lean 4 formalization.

    Args:
        objective: Function mapping candidate value (float/int or dict) -> float score.
        bounds: `(low, high)` tuple for 1D search, or `{name: (low, high)}` dict for multi-D.
        predicate: Optional hard feasibility check `predicate(x) -> bool`.
        direction: `"minimize"` (default) or `"maximize"`.
        max_evals: Evaluation budget cap (default 250, capped at 5000 for UMA safety).
        max_denominator: Max denominator when snapping to a clean Lean 4 rational.
        lean_type: Lean 4 type annotation for `lean_literal` (`"ℝ"`, `"ℚ"`, `"ℕ"`, `"ℤ"`).
        integer: Restrict search to integers.
        seed: Deterministic RNG seed.
        initial: Optional initial guess.
    """
    if direction not in {"minimize", "maximize"}:
        raise ValueError(f"direction must be 'minimize' or 'maximize', got {direction!r}")
    capped_evals = max(1, min(int(max_evals), 5000))

    if isinstance(bounds, dict):
        if not bounds:
            raise ValueError("bounds dict must not be empty")
        return _evolve_multi(
            objective=objective,
            bounds=bounds,
            predicate=predicate,
            direction=direction,
            max_evals=capped_evals,
            max_denominator=max_denominator,
            lean_type=lean_type,
            integer=integer,
            seed=seed,
            initial=initial,
        )

    if not isinstance(bounds, Sequence) or len(bounds) != 2:
        raise ValueError("1D bounds must be a (low, high) pair")
    return _evolve_1d(
        objective=objective,
        bounds=(float(bounds[0]), float(bounds[1])),
        predicate=predicate,
        direction=direction,
        max_evals=capped_evals,
        max_denominator=max_denominator,
        lean_type=lean_type,
        integer=integer,
        seed=seed,
        initial=initial,
    )
