# Climbing Sideways: What 137 Human-Guided Cycles Taught Us About Building AI Harnesses That Discover New Math

### *A computer-science field guide to long-horizon reasoning loops, compiler-verified memory, lateral pivoting, and human-in-the-loop governance — without the hype.*

---

If you hand a frontier language model a 45-year-old open math problem and ask it to prove it in one prompt, you already know what happens. It either hallucinates a plausible-sounding proof with a fatal hidden gap, or it admits defeat after a few paragraphs.

Even if you give it a code interpreter and let it loop for an hour, it usually falls into a different failure mode: **sunk-cost perseveration**. It commits to a flawed intermediate idea early, spends tens of thousands of tokens patching cracks in that same idea, and either overflows its context window or gives up completely.

Over the past few months, while building and running [**Proof-Harness (`proof_harness`)**](https://github.com/dionyziuz/proof_harness) — an open-source neuro-symbolic theorem-proving harness built around Lean 4, Python, and frontier reasoning models — we ran long-horizon, human-in-the-loop proving campaigns on dozens of open Erdős problems.

Let's be completely honest up front: **our harness has not solved a famous 45-year-old open Erdős conjecture from start to finish.** What it *has* done — repeatedly, and with 100% machine-checked rigor — is discover **genuinely new, beyond-literature partial theorems, structural dichotomies, and sharp phase transitions** that neither the model alone nor a short agent run could ever have found.

Two campaigns in particular — **Erdős Problem #243** (74 cycles) and **Erdős Problem #263** (63 cycles) — taught us almost everything we now know about how to architect long-horizon AI discovery systems.

This is not a deep math post. It is a **computer science and systems-engineering post** about what actually separates a noisy LLM loop from a discovery engine — including the mistakes we made along the way, like the time we realized our own audit prompt was telling the AI to quit right before its biggest breakthroughs.

---

## 1. Two Real Runs, One Surprising Pattern

Both Erdős #243 and Erdős #263 are classic open problems about rapidly growing integer sequences whose reciprocals add up to a rational number (or fail to). You do not need to know the number theory to understand the systems lesson. Look at the timeline of both runs:

- **Erdős #243:** For **Cycles 1 through 60**, the system ground deeper and deeper inside a single heavy technical approach (Chinese Remainder Theorem prime-power congruences). It compiled hundreds of valid helper lemmas, hit diminishing returns, and looked stuck against a classical wall. Then, in **Cycles 62 through 74** — just 13 cycles — we pivoted it sideways onto completely different, lightweight observable quantities. Those 13 cycles produced **100% of the genuinely novel, elementary, publishable theorems** we packaged into a standalone Lean 4 repository ([`erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar)) and submitted to the Palomar Registry.
- **Erdős #263:** After early baseline cycles hit a wall around a single threshold, the campaign kept climbing through **545+ verified Lean 4 declarations** across Cycles 37–63. By combining a zero-logarithm algebra trick (adapted with attribution from a permissively licensed Palomar proof of an adjacent problem) with repeated sideways pivots, it broke past its original threshold, uncovered quadratic-reciprocity obstructions, and unlocked a clean proof clearing an entire infinite 1-parameter family of perturbations.

The pattern in both runs was identical: **the breakthroughs did not happen on Turn 1, or even Cycle 10.** They happened after dozens of cycles — *only* when the harness kept the floor solid, prevented context rot, and forced the system to change angles instead of grinding or quitting.

---

## 2. The Seven Systems Principles That Actually Drove Breakthroughs

When people see a long-running AI agent produce novel results, they usually credit either "a smarter model" or "more compute." In our experience, neither is enough on its own. Here are the seven harness-engineering mechanisms that actually mattered.

### 1. Monotonic, Compiler-Verified Memory (Why Patience Compounds)
In a normal chat or agent loop, 50 failed turns just pollute the context window. Time makes the agent *worse*, not better.

In `proof_harness`, every Lean 4 declaration that passes the **zero-trust Lean 4 compiler kernel** — zero errors, zero `sorry` placeholders, zero `native_decide` shortcuts, and `#print axioms` restricted strictly to Lean's three standard axioms — is extracted by an aggregator and permanently banked into `Verified_Library.lean`. Everything broken is ruthlessly pruned.

```text
  Cycle N Attempt ──► Lean 4 Kernel Gate ──► PASS ──► Verified_Library.lean (grows monotonically)
                             │
                             ▼
                           FAIL ──► Pruned (never pollutes Cycle N+1)
```

That changes the economics of time completely. Cycle 63 does not start from scratch, and it does not stand on hallucinated guesses from Cycle 12. It stands on 545 rock-solid, machine-checked building blocks. **Perseverance only works when your memory layer is incorruptible.**

### 2. Fail Fast in Python Before Proving in Lean
Formal proof search in Lean 4 is expensive. Guessing a false lemma and trying to prove it for six turns wastes an entire cycle.

We enforce a mandatory **Turn-1 `<15s` Python falsification gate**: before writing a single line of Lean, the agent must run a quick Python script testing its proposed lemma on *both* positive target examples and **negative controls** (cases where naive bounds must fail). If a counterexample pops out in 0.2 seconds, the idea dies immediately and goes straight into the negative-knowledge ledger.

### 3. Multi-Timescale Control Loops (Turns → Cycles → Synthesis → Deep Audits → Human Supervision)
One of the biggest architectural mistakes in agent design is running one flat loop at one level of abstraction. A developer typing code inside an IDE is in a different cognitive mode from a tech lead reviewing a sprint — and both sit under an engineering lead deciding which projects deserve another quarter.

Our harness splits reasoning across **four distinct timescales**:

| Timescale | Cadence | Role | Job |
| :--- | :--- | :--- | :--- |
| **Inner Loop (Tactical)** | Turns 1–6 (+2 repairs) | High Prover | Write Python checks, write Lean code, fix compiler errors |
| **Mid Loop (Aggregation)** | End of every cycle | Aggregator + Synthesizer | Bank passing `0 sorry` lemmas, prune dead code, summarize state |
| **Outer Loop (Strategic)** | Every 5 cycles (1 tranche) | Deep Trajectory Auditor (`xhigh`) | Zoom out across 5 cycles, detect sunk-cost traps, rewrite `STEERING_GUIDANCE.md` |
| **Supervisory Loop (Human-in-the-Loop)** | Across tranches & campaigns | Human + Supervisor Bot | Monitor milestone/audit alerts, inject high-level directives (`UBER_STEERING.md`), check live literature, decide when to pivot vs. park, and audit final theorem fidelity |

Each layer operates at the right altitude. The inner prover is laser-focused on getting today's 40-line lemma past the Lean compiler; the end-of-tranche auditor looks at the 5-cycle trajectory and asks *"Are we actually moving forward, or polishing a dead end?"*; and the **human-in-the-loop supervisory layer** never micromanages individual Lean tactics — it steers campaign direction, catches live prior art, and holds final judgment on what is genuinely new and worth publishing.

### 4. "Lateral Climbing" (And the Bug Where Our Own Auditor Quit Too Fast)
This was our biggest hard-won lesson from #243 and #263.

Originally, our end-of-tranche auditor had a strict "fast throughput" rule: if the main summit sat behind a known classical barrier and the current proof engine stalled, recommend **PAUSE / PARK**.

That sounded responsible on paper. In practice, **it was too negative and wanted to give up too fast.** Had that rule been strictly enforced on #243 at Cycle 40, we would have parked right before Cycles 62–74 discovered every single publishable theorem in the project.

The mistake was conflating two completely different states:
- **Current engine exhausted** (you squeezed everything out of one technique), vs.
- **Problem exhausted** (there is nothing genuinely new left to discover).

So we redesigned the audit prompt around **Lateral Harvesting**:
1. **3-Tranche Single-Engine Cap:** Never spend more than 2–3 tranches (10–15 cycles) grinding incremental tweaks inside one technical engine.
2. **New Audit Verdict — `Lateral-Invariant Pivot Required (Keep Climbing)`:** When an engine stalls (or drifts into duplicating already-published work), the auditor is *forbidden* from recommending a pause until the system has executed **1–2 dedicated lateral pivots** onto orthogonal angles:
   - *Structural dichotomies:* "Either the conjecture holds, OR every counterexample must obey a sharp structural law."
   - *Averaged / variation / energy criteria:* Replace fragile worst-case pointwise bounds with cumulative variation or window averages.
   - *Infinitely-often triggers & exact `iff` equivalences:* Flip "eventually" rigidity into sharp infinitely-often triggers.
   - *Parametrized family phase transitions:* Test structural theorems on clean 1-parameter families to find exact critical thresholds.
3. **Anti-Poisoning Steering Rule:** When a campaign is running in continuous deep-dive mode, the auditor must never write `PAUSE` into `STEERING_GUIDANCE.md` (which silently poisons the next auto-launched tranche).

The night we deployed that prompt upgrade, both live slots stopped recommending premature pauses and immediately pivoted into their strongest theorems yet.

### 5. Negative-Knowledge Ledgers, Single-Door Focus, and Context Budgets
Three "unsexy" systems rules quietly do half the heavy lifting:

- **Explicit Negative-Knowledge Ledgers (`Retired Traps & HARD BANS`):** Every refuted approach and dead-end hypothesis is written into a compact banned list in `STEERING_GUIDANCE.md`. Without this, long-running agents suffer from amnesia and re-discover the same broken idea 20 cycles later.
- **One Door at a Time:** Every tranche locks onto **one** concrete active door. Letting a prover loop pursue three loosely related subgoals at once produces disconnected islands of lemmas that never wire together.
- **Hard Context Budgets (`< 15 KB` steering):** Every end-of-tranche audit actively *prunes* `STEERING_GUIDANCE.md`. Older retired traps get compressed to one-line bullets. If your steering doc grows unboundedly, attention degrades and the agent loses focus.

### 6. The Analytical Toy-Setting Gate
When a prover stalls for two consecutive cycles trying to prove a heavily quantified general theorem, telling it to "try harder" rarely works.

Instead, the harness triggers an **Analytical Toy-Setting Gate**: stop attacking the general case and first prove (`0 sorry`) the **smallest concrete, non-vacuous toy version** where naive bounds already fail. Once the Lean kernel certifies the exact cancellation mechanism in miniature, lifting it to general parameters becomes dramatically easier.

### 7. Human-in-the-Loop Governance & Open-Source Prior-Art Hygiene
Long-running does **not** mean unattended. The human researcher plays four irreplaceable roles that current LLMs still struggle with:

1. **Live Literature & Crowding Checks:** LLMs have stale training cutoffs. On one of our other campaigns (Erdős #151), a live literature check revealed an April 2026 paper that had already surpassed our asymptotic bound. Catching that saved days of wasted compute and let us immediately rotate the slot to a fresher problem.
2. **Permissive Formal Reuse with Attribution:** Why re-prove classical scaffolding from scratch? By searching open registries like the **Palomar Registry** (`MIT` / `Apache-2.0` Lean 4 libraries) and auto-logging provenance to `palomar_attributions.json`, the harness can adapt verified building blocks cleanly while keeping attribution airtight.
3. **Honest Calibration & Ambition Setting:** Deciding when to push a deep-dive slot continuously overnight ("aim big") vs. when to park cleanly and move on, and keeping progress tracking honest so partial lemmas are never conflated with closing the final `theorem target`.
4. **External Adversarial Review & Fidelity Auditing:** Formalizing the *wrong* statement with `0 sorry` is a real risk (for instance, Lean's `1 / 0 = 0` or `Nat.floor` returning `0` on negative numbers can accidentally make a theorem vacuously true). Submitting our `#243` package to Palomar's automated editorial review caught three subtle provenance, quantifier, and framing issues — even after mechanical verification passed 100%. Treating external review as part of the engineering loop made the final work far stronger.

---

## 3. What This Means for AI-Assisted Discovery (Without the Hype)

It is tempting to look at 500+ machine-verified Lean declarations generated overnight and declare that AI is about to solve every open problem in mathematics. **We don't believe that, and our own logs contradict it.**

Classical 40-year-old barriers do not evaporate just because you run 60 cycles on a strong model. On both #243 and #263, the full open conjectures still stand behind deep, well-known mathematical walls.

What *has* genuinely changed is the **engineering paradigm for exploration**:

- **The unit of progress is no longer a prompt — it is a verified, compounding system.**
- **Reliability comes from architecture, not faith in a single model:** deterministic compilers, fast Python falsification, bounded context, negative-knowledge ledgers, multi-timescale audits, and lateral-pivot rules.
- **The best results come from a tight human–AI loop:** the AI explores at superhuman endurance and verifies every single logical step against a formal kernel; the human checks live literature, sets taste and ambition, decides when to pivot sideways, and audits what the formal statements actually mean.

If you are building long-horizon AI agents — whether for formal mathematics, software verification, or scientific research — our biggest takeaway is simple: **build an incorruptible memory, leash your context, fail fast on toy cases, and teach your system to climb sideways before it gives up.**

---

*All code for the harness is open-source at [`dionyziuz/proof_harness`](https://github.com/dionyziuz/proof_harness), and our standalone Erdős #243 Lean 4 formalization and manuscript are public at [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar).*
