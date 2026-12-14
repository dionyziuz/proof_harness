# Climbing Sideways: How to Supervise AI Math Harnesses in the Age of Lean 4

### *Mathematics is having its AI-coding moment — except with a compiler that verifies mathematical truth, not just syntax. Here is the supervisory playbook and seven systems principles that turn long-running AI proof loops into machine-checked discoveries — and what they teach us about building any agentic harness that hits walls.*

![Climbing Sideways — traversing around an impassable wall onto an open ridge. Image generated with AI.](../images/cs_hero_climbing_sideways.jpg)
*Climbing sideways around an impassable wall onto an open ridge. Image generated with AI.*


---

Mathematics is in flux right now, and if you listen closely to the community, you can hear two emotions at once: **fear and awe**.

For centuries, mathematical proof was a solitary, human-paced craft verified by slow peer review. Today, formal proof assistants like **Lean 4** — paired with frontier reasoning models — are giving mathematics its **AI-coding moment**. Just as AI coding agents exploded the volume of software being generated (faster than traditional human PR review can keep up), AI-driven Lean loops are exploding the volume of formal mathematics being produced — except instead of checking syntax and types, the Lean compiler verifies the mathematical logic itself.

Proofs are becoming modular, machine-checked packages that anyone can import, audit in seconds, and build on top of without trusting a single hand-waved step.

On balance, that is extraordinary news. When verified mathematics moves at software speed, it unlocks better solutions everywhere: safer aerospace and medical software, formally verified cryptographic libraries, tighter optimization algorithms, cleaner physics models, and faster breakthroughs across science and engineering. Of course, the cat is completely out of the bag — you only have to glance at recent headlines to feel the shockwaves, from panic over 256-bit security margins (P-256, SHA-256) and AI-assisted cryptanalysis pressuring post-quantum lattice standards like ML-KEM and ML-DSA, to agencies scrambling to accelerate migration timelines even while clarifying that practical breaks aren't here yet.

Whether you are excited or nervous, formal AI-driven mathematics is already here and moving fast.

In the news, you mostly hear the two extremes: the **fear** (cryptography) and the **awe** (blockbuster milestones like Levent Alpöge's Lean-formalized Riemann Hypothesis breakthrough). But there is a quiet truth that gets lost between the headlines: **there are still a lot of walls that need to be climbed — and even though everything is moving faster now, climbing mountain walls is hard.**

Raw AI speed without good supervision just hits those walls faster. Hundreds of Erdős problems on `conjectures.io` still sit wide open with live bounties on them, and the applied mathematics behind quantum physics — let alone chemistry and biology — remains overwhelmingly open.

There is still so much we don't understand about the world. We *will* get there — the world is already **LEAN-ing** that way — but speed alone isn't what unlocks it.

Hand a strong language model a 45-year-old open conjecture and let it loop overnight, and you will usually watch it do one of two things: hallucinate a plausible-sounding proof with a fatal hidden gap, or fall into **sunk-cost stubbornness** — spending tens of thousands of tokens patching cracks in a doomed approach until it gives up.

Over the past few months, while building and running [**Proof-Harness (`proof_harness`)**](https://github.com/dionyziuz/proof_harness) — an open-source proving harness built around Lean 4, Python, and frontier reasoning models — the AI proposes, Lean's checker decides — we learned that the real bottleneck is no longer *"can an AI write a Lean lemma?"*

It is **how you supervise the search**.

*(Quick terminology note before we dive in: in our harness, a **cycle** is one focused proving run — a few turns where the AI tests an idea in Python, writes Lean 4 code, fixes compiler errors, and banks whatever passes Lean's checker. A **tranche** is a batch of **five cycles**, ending with a strategic zoom-out audit that checks whether we are making real progress or spinning our wheels.)*

This post is split into two layers:
1. **The Supervisory Layer:** how to pick the right problems, break through walls without headbutting them, pivot sideways, and know when to stop.
2. **The Engine Layer:** the seven simple systems principles that keep a long-running Lean 4 harness honest, fast, and compounding.

And at the end, we'll show concrete proof that this works — an **approved, publicly registered Lean 4 entry on the Palomar Registry** that came directly out of climbing sideways.

---

## Part 1: The Supervisory Layer (Strategy Before Compute)

Most people treat an AI harness — whether for math, coding, or autonomous research — like a slot machine: point it at a hard goal, press start, and hope more tokens win. On genuinely hard problems, that rarely gets past the first real wall. Although we forged these four supervisory rules while running formal math campaigns, **they apply just as directly to coding agents and any long-horizon AI workflow**: good strategy before compute beats blind token burn in every domain.

Before we let our harness write a single line of Lean, we now run this strict supervisory playbook.

### 1. Ask Question #1 First: Does This Problem Have Room to Breathe?
Not all open problems are created equal. Before spending a minute of compute, a good supervisor asks one binary question:

> **Does this problem have built-in slack — or is it a zero-slack brick wall?**

- **Zero-slack walls** demand exact, razor-thin perfection everywhere at once — one single exception breaks the whole proof. Throwing an autonomous loop at a zero-slack wall usually burns dozens of cycles going nowhere.
- *Example from `conjectures.io` (**Erdős #28**):* Asks about sets of numbers whose pairwise sums hit *every single* large integer without missing one — zero room for error, zero margin to work with.
- **High-slack problems** give you room to maneuver: a small margin of error, an average instead of a worst-case guarantee, an object *you* get to design, or a single concrete counterexample that settles the whole question.
- *Example from `conjectures.io` (**Erdős #749**):* Almost the exact same setup as #28, except you are allowed to miss a tiny fraction of integers *and* you get to design the set yourself. That small bit of breathing room turns a brick wall into an engineering problem.

If a problem has zero slack and no finite witness path, **park it before you even start.** Taste in problem selection saves more compute than any prompt trick.

### 2. Sketch on Paper, Red-Team Ruthlessly, Then Pour Concrete in Lean
Lean 4's checker is the greatest truth serum in mathematics — once a theorem compiles with no gaps left open, it is 100% bulletproof.

**But Lean is a terrible place to brainstorm high-level strategy.** Testing a completely new proof architecture directly in Lean can cost days of fighting syntax and formatting rules before you discover the underlying math hits a barrier at step 15.

So we split discovery into two phases:
1. **Fast informal sketching + hostile red-teaming:** Generate 2–3 competing proof blueprints on paper in plain math, then actively try to *break* them. Ask: *"Where does this quietly smuggle in an unsolved conjecture?

Where does this variance blow up?"* Kill weak routes in 15 minutes, not 50 cycles.
2. **Lean 4 execution:** Once a blueprint survives red-teaming, hand it to the Lean 4 loop to pour the concrete.

**Informal math picks the right mountain. Lean guarantees you actually climbed it.**

### 3. Four Moves That Break Walls Instead of Headbutting Them
When a proof stalls against a quantitative barrier, telling an AI to "try harder" with the same tool almost never works.

We learned this the hard way in our own logs. On **Erdős #124** (an open problem about building every large whole number out of simple 0-and-1 digit patterns across different number bases), our harness banked **1,202 verified Lean 4 declarations across 144 cycles** — grinding deeper and deeper into tighter classical averaging estimates, only to hit a hard ceiling where every new cycle squeezed another tiny decimal out of the exact same blocked tool without closing the gap. And on **Erdős #243**, Cycles 1–60 spent dozens of cycles pushing deeper inside one heavy prime-power congruence tower — watching constants explode with diminishing returns — before a lateral change of tools finally broke the logjam and uncovered theorems beyond current literature that are now approved and published on the **Palomar Registry** (incubated by the Lean FRO and ICARM, [`PALOMAR-2026-12-11-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039)) and **merged into Google DeepMind's `formal-conjectures`** repository ([PR #10232](https://github.com/google-deepmind/formal-conjectures/pull/10232)).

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

## Part 2: The Engine Layer (7 Systems Principles for Any Long-Horizon Agent Harness)

![Two-Layer Architecture for Long-Horizon AI Harnesses. Image generated with AI.](../images/cs_two_layer_harness.jpg)
*The two-layer stack behind `proof_harness`: strategy before compute on top, an incorruptible compiler/test-verified execution loop underneath. Image generated with AI.*

You don't need to care about Erdős problems for this part to matter. **Every long-horizon AI agent — whether it's an autonomous coding agent refactoring a legacy repo, a debugging agent hunting a race condition, or a research agent exploring new designs — eventually hits walls.** Mathematics just happens to be the most unforgiving stress-test lab in computer science, because a formal proof checker refuses to let an agent bluff its way past a half-working patch.

Good strategy still fails if the underlying loop forgets what it verified, hallucinates helpers, or drowns in its own logs. Here are the seven simple systems principles we forged inside `proof_harness` — and why they translate directly to coding agents and any other long-running agentic harness:

### 1. **Incorruptible Memory (`Verified_Library.lean`):**

In a normal chat loop, 50 failed turns pollute the context and make the model *worse*. In our harness, every Lean result that passes the checker with no gaps is permanently banked into a growing verified library; everything broken is ruthlessly deleted. Cycle 60 stands on hundreds of rock-solid bricks, never on yesterday's guesses.

### 2. **Fail in 0.2 Seconds in Python Before Spending an Hour in Lean:**

Before writing Lean, the agent runs a fast Python check testing its proposed lemma on both positive cases and **negative controls** (cases where naive bounds must fail). Bad ideas die in milliseconds instead of wasting an entire cycle.

### 3. **Four Speeds of Thinking (Don't Use One Flat Loop):**

- *Inner loop (minutes):* write code, fix compiler errors, bank small lemmas.
- *Mid loop (per cycle):* prune broken code, summarize what's verified.
- *Outer loop (every 5 cycles):* zoom out, detect sunk-cost traps, rewrite the steering plan.
- *Human supervisory loop:* check live literature, set taste, approve pivots, and audit final theorem meaning.

### 4. **The Lateral-Climbing Rule:**

When a single proof engine stalls, the outer auditor is explicitly forbidden from recommending a pause until the harness has tried 1–2 sideways pivots onto fresh invariants — and it is never allowed to silently write `PAUSE` into active steering files.

### 5. **Negative-Knowledge Ledgers, One Door at a Time & Context Diets:**

- Write every dead end into a short **banned list** so the agent doesn't rediscover the same broken trick 20 cycles later.
- Lock every tranche to **one concrete door** so lemmas actually connect instead of forming disconnected islands.
- Keep the steering file on a strict **context diet (`< 15 KB`)** by pruning old noise every 5 cycles.

### 6. **Solve the Miniature First (The Toy-Setting Gate):**

If a general theorem stalls for two cycles, stop attacking the general version. Prove the **smallest concrete, non-vacuous toy case** in Lean where naive bounds already fail. Once Lean certifies the trick in miniature, lifting it to the general case is dramatically easier.

As mathematician **Levent Alpöge** put it when describing his own AI-assisted formal breakthrough: *"I had us on the line of combining two quite different ideas present in a toy setting... I guided us to the right situation analogous to that toy setting, and then [the AI] began to leave me in awe."*

### 7. **Live Literature, Permissive Reuse & Hostile Fidelity Audits:**

- **Check live papers** (LLMs have stale cutoffs — catching a fresh preprint early saves days of wasted runs).
- **Reuse verified open libraries:** This is where math's AI-coding moment really compounds. Instead of burning cycles re-proving classical scaffolding from scratch, our harness imports and sanitizes permissively licensed Lean 4 modules with airtight attribution — from **Palomar Registry** entries to classical prime-number-theory packs sliced out of the open-source **GRH** formalization, which we directly reuse as drop-in verified building blocks while formalizing new analytic breakthroughs like **OpenAI's smooth shifted primes** proof.
- **Audit what the Lean statement actually says:** formalizing the *wrong* statement perfectly is a real hazard (for example, Lean's convention that `1 / 0 = 0` can accidentally make a theorem vacuously true). Run hostile external checks on every theorem statement before publishing.

---

## Part 3: Concrete Proof That It Works — How Every Lesson Came Together on Erdős #243

![Erdős #243: Why Climbing Sideways Beat a 60-Cycle Stall. Image generated with AI.](../images/cs_erdos243_pivot_timeline.jpg)
*Sixty cycles stalled against a single congruence wall while our old auditor flashed `PAUSE?` — followed by a Cycle 62 sideways pivot that unlocked our approved Palomar Registry entry (`PALOMAR-2026-12-11-000039`). Image generated with AI.*

It is easy to talk about supervisory playbooks and agent harnesses in the abstract. Here is a real, publicly registered artifact where **every single lesson in Parts 1 and 2 showed up in the logs**.

**Erdős Problem #243** is a 45-year-old open conjecture on rapidly growing integer sequences whose reciprocals add up to a rational number. Here is what actually happened across 74 cycles:

### 1. **60 Cycles of Grinding Inside One Engine (The Stall):**

For **Cycles 1 through 60**, the harness pushed deeper inside a single heavy prime-power congruence approach. Thanks to **incorruptible memory (`Verified_Library.lean`)**, it didn't rot — it banked hundreds of valid Lean 4 lemmas — *but* constants were exploding and returns were diminishing.

Under our old efficiency rule, the auditor kept wanting to pull the plug and recommend `PAUSE`.

### 2. **Perseverance + The Sideways Pivot (Cycles 62–74):**

Thank goodness we persevered instead of walking away. Rather than grinding 60 more cycles inside the same congruence tower, we logged the exhausted routes into our **negative-knowledge ledger**, trimmed the steering context, and forced a **lateral pivot** onto lightweight, observable invariants.

Starting in Cycle 62 and **unlocking in full around Cycles 70–74**, the harness broke into completely fresh, elementary territory — discovering **100% of our genuinely novel, beyond-literature theorems**: new positive-variation and coprimality dichotomies, exponential repulsion laws, and a sharp phase transition across a clean 1-parameter family.

### 3. **Fast Python Falsification + Miniature Toy Checks:**

Every one of those late-cycle theorems was stress-tested in milliseconds with Python negative controls before touching Lean, and stalled steps were cracked by proving minimal concrete cases first and lifting them to general parameters.

### 4. **Hostile Fidelity Auditing & Minimal Packaging (The Last Mile):**

Passing the Lean compiler was not the finish line. Before publishing, we stripped away the 60 cycles of dead-weight congruence scaffolding down to the **minimal transitive dependency closure**, checked live literature so our novelty claims were 100% honest, and ran hostile external audits on every theorem statement to catch subtle formalization traps (like Lean's totalization defaults and edge-case quantifiers).

### 5. **Published on the Palomar Registry & Merged into Google DeepMind's `formal-conjectures`:**

We packaged the standalone Lean 4 repository (no gaps, strictest compiler settings) and companion manuscript into [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar) and submitted it to the **Palomar Registry** (incubated by the Lean FRO and ICARM) — where it passed mechanical verification and automated editorial review and is now **approved and publicly registered as [`PALOMAR-2026-12-11-000039`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039)**. We also submitted the formalized results to **Google DeepMind's `formal-conjectures`** repository, where the pull request has been **merged ([`google-deepmind/formal-conjectures#10232`](https://github.com/google-deepmind/formal-conjectures/pull/10232))**.

Had we listened to the premature `PAUSE` at Cycle 40 or Cycle 60, none of it would exist. We are not claiming AI just solved every classic open problem in mathematics — the full Erdős #243 conjecture still stands behind a deep classical barrier. What `PALOMAR-2026-12-11-000039` proves is something far more practical and repeatable: **a compiler-verified harness under disciplined supervision can persevere past a 60-cycle stall, climb sideways beyond existing literature, and leave behind permanent, 100% machine-checked mathematics.**

---

## The Takeaway: What Every Agent Builder Can Steal From Math

Mathematics is entering its AI-coding era, and the ripple effects will reach far beyond pure theory — accelerating science, formal verification, and software engineering while forcing fields like cryptography to evolve faster than ever.

But the deepest lesson here isn't just for mathematicians — **it is for every computer scientist and engineer building long-horizon AI agents.** Whether your harness is writing production code, fixing gnarly distributed-systems bugs, auditing smart contracts, or proving theorems, **your agent is going to hit walls.** When it does, throwing more tokens at the same flat loop won't save it.

The lessons forged against the hardest problems in mathematics map 1-to-1 onto any serious agentic system:
- **Pick problems with room to breathe** (and decompose rigid goals into testable, high-slack subgoals).
- **Sketch and red-team cheaply before committing to expensive build/verify cycles.**
- **Make memory incorruptible** (only commit what passes a deterministic compiler or test suite; ruthlessly prune everything else).
- **Fail in milliseconds on a miniature repro** before grinding on the full system.
- **Keep a negative-knowledge ledger and a strict context diet** so long runs compound instead of rotting.
- **Separate execution from strategy** across multiple timescales — and teach your supervisor when to **climb sideways** instead of quitting or headbutting the same wall.

The models are only half the story. The real breakthrough is the harness — and the supervisor sitting above it.

---

*All code for the harness is open-source at [`dionyziuz/proof_harness`](https://github.com/dionyziuz/proof_harness), and our approved Palomar Registry formalization (`PALOMAR-2026-12-11-000039`) and manuscript are public at [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar).*

*Disclosure: this article was written with AI assistance, based on my own work building and running the harness described above. The mathematics it reports is machine-checked in Lean 4 and publicly registered; links are in the text.*
