# Climbing Sideways: How to Supervise AI Math Harnesses in the Age of Lean 4

### *Mathematics is having its AI-coding moment — except with a compiler that never lies. Here is the supervisory playbook and seven simple systems principles that turn long-running AI proof loops into real, machine-checked discoveries.*

---

Mathematics is in flux right now, and if you listen closely to the community, you can hear two emotions at once: **fear and awe**.

For centuries, mathematical proof was a solitary, human-paced craft verified by slow peer review. Today, formal proof assistants like **Lean 4** — paired with frontier reasoning models — are giving mathematics its **AI-coding moment**. Just as AI coding agents exploded the volume of software being generated (faster than traditional human PR review can keep up), AI-driven Lean loops are exploding the volume of formal mathematics being produced — except with a mathematical compiler that never lies. Proofs are becoming modular, machine-checked packages that anyone can import, audit in seconds, and build on top of without trusting a single hand-waved step.

On balance, that is extraordinary news. When verified mathematics moves at software speed, it unlocks better solutions everywhere: safer aerospace and medical software, formally verified cryptographic libraries, tighter optimization algorithms, cleaner physics models, and faster breakthroughs across science and engineering. Of course, the cat is completely out of the bag — you only have to glance at recent headlines to feel the shockwaves, from panic over 256-bit security margins (P-256, SHA-256) and AI-assisted cryptanalysis pressuring post-quantum lattice standards like ML-KEM and ML-DSA, to agencies scrambling to accelerate migration timelines even while clarifying that practical breaks aren't here yet. Whether you are excited or nervous, formal AI-driven mathematics is already here and moving fast.

In the news, you mostly hear the two extremes: the **fear** (cryptography) and the **awe** (blockbuster milestones like Levent Alpöge's Lean-formalized Riemann Hypothesis breakthrough). But there is a quiet truth that gets lost between the headlines: **there are still a lot of walls that need to be climbed — and even though everything is moving faster now, climbing mountain walls is hard.** Raw AI speed without good supervision just hits those walls faster. Hundreds of Erdős problems on `conjectures.io` still sit wide open with live bounties on them, and the applied mathematics behind quantum physics — let alone chemistry and biology — remains overwhelmingly open. There is still so much we don't understand about the world. We *will* get there — the world is already **LEAN-ing** that way — but speed alone isn't what unlocks it.

Hand a strong language model a 45-year-old open conjecture and let it loop overnight, and you will usually watch it do one of two things: hallucinate a plausible-sounding proof with a fatal hidden gap, or fall into **sunk-cost perseveration** — spending tens of thousands of tokens patching cracks in a doomed approach until its context rots or it gives up.

Over the past few months, while building and running [**Proof-Harness (`proof_harness`)**](https://github.com/dionyziuz/proof_harness) — an open-source neuro-symbolic proving harness built around Lean 4, Python, and frontier reasoning models — we learned that the real bottleneck is no longer *"can an AI write a Lean lemma?"*

It is **how you supervise the search**.

*(Quick terminology note before we dive in: in our harness, a **cycle** is one focused proving run — a few turns where the AI tests an idea in Python, writes Lean 4 code, fixes compiler errors, and banks whatever passes the kernel. A **tranche** is a batch of **five cycles**, ending with a strategic zoom-out audit that checks whether we are making real progress or spinning our wheels.)*

This post is split into two layers:
1. **The Supervisory Layer:** how to pick the right problems, break through walls without headbutting them, pivot sideways, and know when to stop.
2. **The Engine Layer:** the seven simple systems principles that keep a long-running Lean 4 harness honest, fast, and compounding.

And at the end, we'll show concrete proof that this works — an **approved, publicly registered Lean 4 entry on the Palomar Registry** that came directly out of climbing sideways.

---

## Part 1: The Supervisory Layer (Strategy Before Compute)

Most people treat an AI math harness like a slot machine: pick a famous conjecture, press start, and hope more tokens win. On genuinely hard problems, that rarely gets past the first real wall. Before we let our harness write a single line of Lean, we now run a strict supervisory playbook.

### 1. Ask Question #1 First: Does This Problem Have Room to Breathe?
Not all open problems are created equal. Before spending a minute of compute, a good supervisor asks one binary question:

> **Does this problem have built-in slack — or is it a zero-slack brick wall?**

- **Zero-slack walls** demand exact, razor-thin perfection everywhere at once (pointwise bounds with zero margin, or rigid universal structures where one missing piece breaks everything). Throwing an autonomous loop at a zero-slack wall usually burns 80 cycles going nowhere.
  - *Examples from `conjectures.io`:* **Erdős #28** (the classic Erdős–Turán conjecture asking for unbounded representations $1_A * 1_A(n)$ whenever $A + A$ covers *every* large integer — zero density slack), **Erdős #699** (requiring a prime factor $p \ge i$ dividing $\gcd(\binom{n}{i}, \binom{n}{j})$ for *every single* pair $1 \le i < j \le n/2$ with zero exceptions), or **Erdős #263** (universal irrationality sequences with no structural margin).
- **High-slack problems** give you room to maneuver: an $\varepsilon$ margin, an average or density result instead of a worst-case pointwise claim, an existential construction where *you* get to design the object, or a finite counterexample where a single witness wins the whole problem.
  - *Examples from `conjectures.io`:* **Erdős #749** (instead of covering *all* integers like #28, you get an $\varepsilon$ margin — lower density $\ge 1 - \varepsilon$ — and you get to design the set $A$), **Erdős #1192** (instead of a worst-case pointwise bound on representations, it only asks for a bounded $L^2$ average $\sum_{n \le x} f_r(n)^2 \ll x$), **Erdős #467** (purely existential — you get to choose both the residue classes and how to split the primes), and **Erdős #307** (a single finite pair of prime sets $P, Q$ with $(\sum_{p \in P} 1/p)(\sum_{q \in Q} 1/q) = 1$ closes the problem completely).

If a problem has zero slack and no finite witness path, **park it before you even start.** Taste in problem selection saves more compute than any prompt trick.

### 2. Sketch on Paper, Red-Team Ruthlessly, Then Pour Concrete in Lean
Lean 4's compiler kernel is the greatest truth serum in mathematics — once a theorem compiles with `0 sorry` and standard axioms only, it is 100% bulletproof.

**But Lean is a terrible place to brainstorm high-level strategy.** Testing a completely new proof architecture directly in Lean can cost days of fighting syntax and type coercions before you discover the underlying math hits a barrier at step 15.

So we split discovery into two phases:
1. **Fast informal sketching + hostile red-teaming:** Generate 2–3 competing proof blueprints on paper in plain math, then actively try to *break* them. Ask: *"Where does this quietly smuggle in an unsolved conjecture? Where does this variance blow up?"* Kill weak routes in 15 minutes, not 50 cycles.
2. **Lean 4 kernel execution:** Once a blueprint survives red-teaming, hand it to the Lean 4 loop to pour the concrete.

**Informal math picks the right mountain. The Lean 4 kernel guarantees you actually climbed it.**

### 3. Four Moves That Break Walls Instead of Headbutting Them
When a proof stalls against a quantitative barrier, telling an AI to "try harder" with the same tool almost never works.

We learned this the hard way in our own logs. On **Erdős #124** (writing all large integers using restricted base-$d_i$ digits), our harness banked **1,202 verified Lean 4 declarations across 144 cycles** — grinding deeper and deeper into tighter pointwise $L^2$ and Cauchy–Schwarz estimates on Riesz products, only to hit a hard variance ceiling where every new cycle squeezed another decimal out of the exact same blocked tool without clearing the minor arcs. And on **Erdős #243**, Cycles 1–60 spent dozens of cycles pushing deeper inside one heavy prime-power congruence tower — watching constants explode with diminishing returns — before a lateral change of tools finally broke the logjam.

Across dozens of campaigns, the breakthroughs that actually cracked hard walls all came from four remarkably simple, general moves:

1. **Trade sharp perfection for room to breathe.** If the theorem only needs a slightly weaker density or an existential lower bound, stop chasing textbook-sharp constants. Spend that extra slack on a simpler, cleaner structure you can actually control.
2. **Design your own playing field.** When proving something *exists*, don't fight messy generic objects. Restrict yourself to a custom-built support with **built-in symmetry and factorability** (clean modular structure, smooth building blocks, or group symmetries) so cancellations happen automatically.
3. **Lift the problem when simple averages jam.** Often a straightforward second-moment or variance bound hits a hard ceiling because overlapping pieces interfere with each other. Instead of tweaking the same bound forever, **lift the state space** — attach extra labels or memory coordinates and pass to higher moments so the overlapping pieces disentangle cleanly.
4. **Separate the rare troublemakers from the quiet majority.** Don't try to prove cancellation *everywhere* at once (that's where the hardest unsolved barriers hide). Split the space into two pieces: show the "bad" exceptional points are tiny and sparse, and let the clean bulk cancel everything else.

### 4. Climb Sideways — and Know When to Stop
This was our biggest supervisory lesson: **never confuse *"this tool is exhausted"* with *"this problem is exhausted."***

Early on, our own automated auditor had a strict efficiency rule: if the main approach stalled against a known barrier, recommend **PAUSE**. That sounded disciplined — until **Erdős #243** showed us it was telling the harness to quit *right before its biggest discoveries*: after 60 stalled cycles, persevering and pivoting sideways unlocked our entire approved Palomar Registry publication around Cycles 70–74 (full breakdown in Part 3).

So we codified two rules into our supervisor:
- **Cap single-engine grinding (3 tranches max):** Never let a loop spend 40+ cycles squeezing tiny decimal improvements out of one heavy technique. When progress narrows, force a **lateral pivot** onto orthogonal angles: structural dichotomies (*"either the conjecture holds, or every counterexample must obey a sharp law"*), averaged variation criteria instead of fragile pointwise bounds, or exact phase transitions on clean 1-parameter families.
- **Know when to stop cleanly:** After you've made a genuine creative climb and run your lateral pivots, if the remaining summit sits behind a true classical wall and no novel frontier beyond human literature remains — **publish what you proved, log what failed, park cleanly, and move to the next mountain.**

---

## Part 2: The Engine Layer (7 Simple Systems Principles)

Good strategy still fails if the underlying loop forgets what it proved, hallucinates helpers, or drowns in its own logs. Here are the seven simple engineering rules inside `proof_harness` that make long-horizon runs compound instead of rot:

1. **Incorruptible Memory (`Verified_Library.lean`):**
   In a normal chat loop, 50 failed turns pollute the context and make the model *worse*. In our harness, every Lean declaration that passes the compiler with `0 sorry` and standard axioms only is permanently banked into a growing verified library; everything broken is ruthlessly deleted. Cycle 60 stands on hundreds of rock-solid bricks, never on yesterday's guesses.
2. **Fail in 0.2 Seconds in Python Before Spending an Hour in Lean:**
   Before writing Lean, the agent runs a fast Python check testing its proposed lemma on both positive cases and **negative controls** (cases where naive bounds must fail). Bad ideas die in milliseconds instead of wasting an entire cycle.
3. **Four Speeds of Thinking (Don't Use One Flat Loop):**
   - *Inner loop (minutes):* write code, fix compiler errors, bank small lemmas.
   - *Mid loop (per cycle):* prune broken code, summarize what's verified.
   - *Outer loop (every 5 cycles):* zoom out, detect sunk-cost traps, rewrite the steering plan.
   - *Human supervisory loop:* check live literature, set taste, approve pivots, and audit final theorem meaning.
4. **The Lateral-Climbing Rule:**
   When a single proof engine stalls, the outer auditor is explicitly forbidden from recommending a pause until the harness has tried 1–2 sideways pivots onto fresh invariants — and it is never allowed to silently write `PAUSE` into active steering files.
5. **Negative-Knowledge Ledgers, One Door at a Time & Context Diets:**
   - Write every dead end into a short **banned list** so the agent doesn't rediscover the same broken trick 20 cycles later.
   - Lock every tranche to **one concrete door** so lemmas actually connect instead of forming disconnected islands.
   - Keep the steering file on a strict **context diet (`< 15 KB`)** by pruning old noise every 5 cycles.
6. **Solve the Miniature First (The Toy-Setting Gate):**
   If a general theorem stalls for two cycles, stop attacking the general version. Prove the **smallest concrete, non-vacuous toy case** in Lean where naive bounds already fail. Once the kernel certifies the trick in miniature, lifting it to the general case is dramatically easier. As mathematician **Levent Alpöge** put it when describing his own AI-assisted formal breakthrough: *"I had us on the line of combining two quite different ideas present in a toy setting... I guided us to the right situation analogous to that toy setting, and then [the AI] began to leave me in awe."*
7. **Live Literature, Permissive Reuse & Hostile Fidelity Audits:**
   - **Check live papers** (LLMs have stale cutoffs — catching a fresh preprint early saves days of wasted runs).
   - **Reuse verified open libraries:** This is where math's AI-coding moment really compounds. Instead of burning cycles re-proving classical scaffolding from scratch, our harness imports and sanitizes permissively licensed Lean 4 modules with airtight attribution — from **Palomar Registry** entries to classical prime-number-theory packs sliced out of the open-source **GRH** formalization, which we directly reuse as drop-in verified building blocks while formalizing new analytic breakthroughs like **OpenAI's smooth shifted primes** proof.
   - **Audit what the Lean statement actually says:** formalizing the *wrong* statement with `0 sorry` is a real hazard (for example, Lean's convention that `1 / 0 = 0` can accidentally make a theorem vacuously true). Run hostile external checks on every theorem statement before publishing.

---

## Part 3: Concrete Proof That It Works — How Every Lesson Came Together on Erdős #243

It is easy to talk about supervisory playbooks and agent harnesses in the abstract. Here is a real, publicly registered artifact where **every single lesson in Parts 1 and 2 showed up in the logs**.

**Erdős Problem #243** is a 45-year-old open conjecture on rapidly growing integer sequences whose reciprocals add up to a rational number. Here is what actually happened across 74 cycles:

1. **60 Cycles of Grinding Inside One Engine (The Stall):**
   For **Cycles 1 through 60**, the harness pushed deeper inside a single heavy prime-power congruence approach. Thanks to **incorruptible memory (`Verified_Library.lean`)**, it didn't rot — it banked hundreds of valid Lean 4 lemmas — *but* constants were exploding and returns were diminishing. Under our old efficiency rule, the auditor kept wanting to pull the plug and recommend `PAUSE`.
2. **Perseverance + The Sideways Pivot (Cycles 62–74):**
   Thank goodness we persevered instead of walking away. Rather than grinding 60 more cycles inside the same congruence tower, we logged the exhausted routes into our **negative-knowledge ledger**, trimmed the steering context, and forced a **lateral pivot** onto lightweight, observable invariants. Starting in Cycle 62 and **unlocking in full around Cycles 70–74**, the harness broke into completely fresh, elementary territory — discovering **100% of our genuinely novel, beyond-literature theorems**: new positive-variation and coprimality dichotomies, exponential repulsion laws, and a sharp phase transition across a clean 1-parameter family.
3. **Fast Python Falsification + Miniature Toy Checks:**
   Every one of those late-cycle theorems was stress-tested in milliseconds with Python negative controls before touching Lean, and stalled steps were cracked by proving minimal concrete cases first and lifting them to general parameters.
4. **Hostile Fidelity Auditing & Minimal Packaging (The Last Mile):**
   Passing the Lean compiler was not the finish line. Before publishing, we stripped away the 60 cycles of dead-weight congruence scaffolding down to the **minimal transitive dependency closure**, checked live literature so our novelty claims were 100% honest, and ran hostile external audits on every theorem statement to catch subtle formalization traps (like Lean's totalization defaults and edge-case quantifiers).
5. **Approved and Registered on the Palomar Registry:**
   We packaged the standalone Lean 4 repository (`0 sorry`, `-DwarningAsError=true`, standard axioms only) and companion manuscript into [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar) and submitted it to the **Palomar Registry** — where it passed mechanical verification and editorial review and is now **approved and publicly registered as [`PALOMAR-2026-12-11-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039)**.

Had we listened to the premature `PAUSE` at Cycle 40 or Cycle 60, none of it would exist. We are not claiming AI just solved every classic open problem in mathematics — the full Erdős #243 conjecture still stands behind a deep classical barrier. What `PALOMAR-2026-12-11-000039` proves is something far more practical and repeatable: **a compiler-verified harness under disciplined supervision can persevere past a 60-cycle stall, climb sideways beyond existing literature, and leave behind permanent, 100% machine-checked mathematics.**

---

## The Takeaway

Mathematics is entering its open-source, compiler-verified era. That shift is going to accelerate discovery across science, engineering, and computing in ways we are only beginning to see — while forcing us to stay sharp about the places where faster math raises new stakes.

If you are building long-horizon AI systems for math, verification, or scientific discovery, remember that the models are only half the story. The real magic is the supervisor above the loop: **pick problems with room to breathe, sketch and red-team before pouring concrete, build an incorruptible memory, climb sideways when an engine stalls, and know when to publish and move on.**

---

*All code for the harness is open-source at [`dionyziuz/proof_harness`](https://github.com/dionyziuz/proof_harness), and our approved Palomar Registry formalization (`PALOMAR-2026-12-11-000039`) and manuscript are public at [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar).*
