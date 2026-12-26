# Pull Requests for Pure Math: How Lean 4, Palomar, and AI Harnesses Are Turning Conjectures into Open-Source Projects

### *Software engineering has Git, pull requests, and CI/CD. Pure mathematics still ran on centuries-old journal workflows — until proof checkers, a public registry, and AI harnesses like Google's Aletheia and AlphaProof Nexus, and our own proof_harness, gave conjectures a build system.*

![Pull Requests for Pure Math cover illustration](https://raw.githubusercontent.com/dionyziuz/proof_harness/main/docs/articles/pull-requests-for-pure-math-cover.jpg)
*Illustration generated with AI — where open-source software workflows meet formal mathematics.*

---

If a stranger opens a pull request on an open-source repository tonight, nobody asks where they went to school. The continuous integration pipeline runs the test suite, checks the types, and tells the maintainers in thirty seconds whether the patch breaks the build.

Pure mathematics never had that luxury. For three hundred years, sharing a new proof meant mailing a PDF to a journal, waiting a year for anonymous referees to check every line by hand, and hoping nobody missed a subtle flaw on page forty-two. *Disclosure: this article was written with AI assistance, based on my own work building and running the open-source proving harness and Lean 4 formalizations described below.*

Over the past few months, building and running [**Proof-Harness (`proof_harness`)**](https://github.com/dionyziuz/proof_harness) — an open-source proving loop wrapped around **Lean 4** — I watched that centuries-old workflow crack wide open. Working as a systems builder rather than a tenured number theorist, I shipped multiple machine-verified Lean 4 contributions to a new public registry called **Palomar**, had one merged into Google DeepMind's `formal-conjectures` repository, and saw two cited on **Wolfram MathWorld**.

That did not happen because AI suddenly made me a mathematical genius. It happened because pure mathematics finally got a compiler, a package registry, and a build system.

The same stack that let strangers ship software together now lets strangers ship verified mathematics together. That means more productivity and faster progress for everyone — first in math, then in physics, chemistry, biology, and beyond.

---

## Why Math Collaboration Never Scaled Before

Software scales to thousands of strangers because verification is cheap. You do not need to trust a contributor's résumé when a compiler and automated test suite can verify their patch before a human ever reads line one.

In pure mathematics, verification has always been the bottleneck. Even ambitious crowd-sourced experiments like the **Polymath Project** — where top mathematicians collaborated openly on blogs and wikis — ran headfirst into an immense human auditing cost. Every time someone proposed a clever shortcut, senior researchers had to drop everything and verify whether a hidden edge case quietly blew up the argument.

That trust bottleneck also created the "outsider problem." Research mathematicians receive a steady stream of unsolicited PDFs claiming to solve famous conjectures, and almost all of them contain subtle errors buried in dense prose. Because checking an unverified proof takes hours or days of expert time, the rational default for any busy mathematician was simple: ignore anyone without institutional credentials.

Without an automated truth check, mathematics could never have an open-source ecosystem.

---

## The New Stack: Git, CI/CD, and npm for Mathematics

In 2026, three pieces of infrastructure clicked together to give pure mathematics the exact stack software engineers take for granted.

1. **Lean 4 as the compiler and CI pipeline:** **Lean 4** (along with its community library, **Mathlib**) is a programming language for mathematics where every logical step is checked mechanically by a strict verifier. If a proof compiles with no gaps left open and relies only on standard mathematical foundations, the logic is airtight — regardless of whether the author holds a Fields Medal or runs a single GPU at home.
2. **Palomar Registry as the package manager:** Incubated jointly by the **Lean Focused Research Organization (Lean FRO)** and the **Institute for Computer-Aided Reasoning in Mathematics (ICARM)**, the [**Palomar Registry**](https://palomar-registry.org) opened on **August 18, 2026**, announced by Terence Tao,. Every entry pins an immutable GitHub commit with a small set of pinned files — `Challenge.lean` (the human-auditable claim), `Solution.lean` (the verified proof), `comparator.json` (which declarations to check), and `formalization.yaml` (metadata and provenance) — decoupling logical validity from slow journal gatekeeping.
3. **Agentic harnesses as the labor force:** Inspired by Google DeepMind's **Aletheia** (a natural-language research agent built on Gemini Deep Think) and **AlphaProof** (which pairs search with Lean 4), open-source harnesses like [`proof_harness`](https://github.com/dionyziuz/proof_harness) automate the grinding loop: the AI proposes, Python checks small cases in milliseconds, and Lean's checker decides what survives. That frees the human to act as systems architect, literature checker, and adversarial auditor.

Palomar is not a rubber-stamp registry, either. Every submission passes through an automated verification pipeline — including Lean's checker, a declaration comparator (`Comparator`), and an automated statement-fidelity review that checks whether your informal abstract actually matches your formal theorem.

I learned firsthand how unforgiving that pipeline is. Before my submissions cleared review, Palomar's automated checks flagged real packaging oversights, subtle edge-case wording mismatches between the paper and the Lean code, and missing attribution details. Getting a green badge felt less like publishing a blog post and more like surviving a strict production deployment review.

### Why Lean Verification Beats LaTeX in the Age of AI

For decades, **LaTeX** was the gold standard for sharing mathematics, but LaTeX is a typesetting language, not a truth engine. It will happily compile a gorgeous, publication-grade PDF of a completely broken proof — silently swallowing a flipped sign, a missing positivity hypothesis, or a hand-waved "it is easy to see."

In the era of large language models, that gap has become existential. Today, any frontier model can generate ten pages of fluent, authoritative-sounding LaTeX that looks indistinguishable from a journal paper while hiding a fatal logical flaw on page four.

**Lean 4** flips the script completely. Its verifier refuses to compile until every single edge case, domain boundary, and quantifier order is discharged with mathematical certainty — turning proofs from persuasive prose into executable, artifacts that neither humans nor AI can bluff past.

---

## Case Studies from the Trenches: Erdős #243, #257, and Swarming #699

Abstract infrastructure sounds nice on paper, so let's look at what actually happens when you point this stack at decades-old open problems curated on Thomas Bloom's [**Erdős Problems**](https://www.erdosproblems.com) site.

### Erdős #243: Climbing Sideways Into Wolfram MathWorld

**Erdős Problem #243** asks a 60-year-old question about fast-growing sequences of whole numbers whose reciprocals add up to an exact fraction, like Sylvester's classic sequence (`2, 3, 7, 43, 1807, ...`, where `1/2 + 1/3 + 1/7 + 1/43 + ... = 1`). For sixty proving cycles, our harness hammered against a classical wall with diminishing returns.

Instead of burning more compute on the same approach, we pivoted sideways toward structural rules any counterexample would have to obey. That pivot unlocked twelve machine-checked theorems — including an exact `[1/2, 3/2)` phase-transition boundary for rounded doubly-exponential sequences — registered on Palomar as [**`PALOMAR-2026-12-11-000039`**](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039) and merged into Google DeepMind's `formal-conjectures` repository in [**PR #10232**](https://github.com/google-deepmind/formal-conjectures/pull/10232). Even more surreal: the result is now cited on [**Wolfram MathWorld's Sylvester's Sequence page**](https://mathworld.wolfram.com/SylvestersSequence.html), which explicitly notes that the Palomar Registry verified the AI-assisted Lean proofs.

### Erdős #257: Building on Another Contributor's Registry Entries

**Erdős Problem #257** asks whether summing `1 / (2^n - 1)` over any infinite subset of positive integers always yields an irrational number. Before writing a line of Lean, I inspected prior Palomar entries by **Will Cook** (`PALOMAR-2026-10-21-000018` and `PALOMAR-2026-10-21-000020`), who had already formalized the sparse case where the reciprocals of the chosen integers converge.

Because his machine-checked scope was crystal clear, we aimed our harness strictly at the complementary territory: dense and zero-density sets whose reciprocals diverge, such as sums of two squares and prime-parity families. That work produced fifteen pure-Mathlib theorems registered as [**`PALOMAR-2026-12-16-000035`**](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000035) and cited on [**Wolfram MathWorld's Erdős Problems page**](https://mathworld.wolfram.com/ErdosProblems.html) under "Reciprocal Mersenne numbers." That is how open-source software works: you read the existing package, avoid duplicating it, and ship the adjacent module.

### Erdős #699: Watching a Conjecture Get Swarmed Like a GitHub Repo

Nothing captures this cultural shift better than **Erdős Problem #699**, which asks whether for every `1 <= i < j <= n/2`, there is always a prime `p >= i` dividing the greatest common divisor of two binomial coefficients, `choose(n, i)` and `choose(n, j)`.

When we ran `proof_harness` on #699, we adapted an existing open-source Lean proof of the Weak Prime Number Theorem from Alex Kontorovich and Terence Tao's [`PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) repository, extended earlier subcases recorded by **Liam Price**, and pushed the `i = 3` case down to an explicit structural wall before pausing honestly. We packaged those fifteen partial theorems as [**`PALOMAR-2026-12-14-000063`**](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000063).

Within weeks, #699 looked less like a solitary math problem and more like an active GitHub issue tracker. Independent builders and researchers were swarming different slices of the exact same conjecture. They include **Paul J. Lee** (`Paulee314/erdos699`, `doi:10.5281/zenodo.25306666`), **`rolottr`** (`rolottr/erdos-699-binomial-gcd`, `PALOMAR-2026-12-25-000053`), **Plasma AI**, **Wouter van Doorn** and **Rocca**, **`zpx320`**, and **Liam Price**.

Both Paul J. Lee's repository and `rolottr`'s subsequent Palomar entry now directly cite `PALOMAR-2026-12-14-000063`. That is verified territory stacking on verified territory, in real time.

---

## What Changes When Math Becomes Open-Source Software

When a compiler handles line-by-line logical soundness, the hard part of mathematics does not disappear. It moves upward.

- **Decomposition beats brute force:** Just like in large software systems, the winning move is breaking a scary monolith into clean, reusable lemmas with clear interfaces. A messy monolithic proof stalls every AI harness; a clean abstraction unlocks five downstream theorems at once.
- **The new bug class is misformalization:** Lean guarantees that your proof matches your formal statement, not that your formal statement matches what Erdős actually meant. A single misplaced quantifier or hidden vacuity trap can let an AI prove a completely trivial statement with zero compiler warnings. Auditing `Challenge.lean` with hostile human eyes is now the most important job in the loop.
- **Readability friction is real — and worth confronting honestly:** Many working mathematicians rightly complain that AI-generated Lean proofs can be sprawling, alien, and hard for humans to learn from. They have a point: a ten-thousand-line machine proof verifies *that* a theorem is true, not always *why* it is true. Still, outsourcing baseline validity to a mechanical checker frees human minds to focus on conceptual insight, cleaner refactors, and the deeper walls that remain.

---

## Beyond Number Theory: Physics Is Next — Then Chemistry and Biology

Those Erdős examples are all number theory — the cleanest proving ground for early formal checkers — **but this build system is already crossing into mathematical physics**. On Palomar, I have already registered a machine-verified physics entry in quantum information and holographic tensor networks ([**`PALOMAR-2026-12-22-000047`**](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000047), *Quantum Tensor Entropy*), with follow-up Lean 4 formalizations in holographic quantum error correction ([`quantum-tensor-qec-palomar`](https://github.com/dionyziuz/quantum-tensor-qec-palomar)) and quantum LDPC codes ([`quantum-tensor-qldpc-palomar`](https://github.com/dionyziuz/quantum-tensor-qldpc-palomar)) already built and submitted.

And this is not just re-proving old textbook theorems for sport — **formalizing physics in Lean can surface genuinely new, tactical quantitative findings**. In our holographic quantum error-correction formalization, proving an exact perturbed non-commuting relative-entropy decomposition inside Lean quantified how, under physical depolarizing noise, naive commuting modular-energy estimates miss almost the entire error budget: at realistic low error rates (p = 10⁻⁴), pure non-commuting coherence leakage accounts for **94.2% of the total defect (16.4× the modular-energy term)**.

![Perturbed Non-Commuting JLMS Gap Chart](https://raw.githubusercontent.com/dionyziuz/proof_harness/main/docs/articles/jlms-coherence-gap-chart.png)
*Exact decomposition of the perturbed JLMS relative-entropy defect into non-commuting coherence loss vs. commuting modular-energy loss from `quantum-tensor-qec-palomar` (rational dominance bounds at p ≥ 0.25 certified in Lean 4; Willow-scale p = 10⁻⁴ to 10⁻¹ evaluated numerically from the exact closed-form formula).*

Once formal verification and agentic harnesses mature in mathematical physics, **chemistry and biology are next**. From verified quantum-chemistry bounds and statistical-mechanics invariants to formal models of biochemical pathways and systems biology, every quantitative science ultimately rests on mathematical structure that can be checked, versioned, and composed like open-source code.

---

## Honest Scope: What This Does Not Claim

Before anyone gets carried away, let's be completely transparent about the limits here. None of the entries mentioned above — on Erdős #243, #257, or #699 — solve those conjectures in full. They are verified partial theorems and structural reductions that narrow down where any remaining counterexample could hide.

Equally important: mechanical verification in Lean 4 guarantees logical soundness of the formal statements, **not** traditional human peer review of mathematical novelty or significance. These 2026 AI-assisted results have not yet gone through formal journal refereeing, and anyone building on them should treat them with the same healthy skepticism they bring to any fast-moving preprint.

---

## The End of the Lone Genius Myth

AI is not replacing mathematicians any more than Git replaced programmers. It is giving mathematics a build system.

If you are a software engineer who always loved math from the sidelines, the gate is open. Install **Lean 4**, browse **Mathlib**, inspect a `Challenge.lean` file on the [**Palomar Registry**](https://palomar-registry.org), or clone [**`proof_harness`**](https://github.com/dionyziuz/proof_harness) and try formalizing a single lemma. You do not need permission to contribute a verified brick to the wall.

And if you are a working mathematician — please **do not throw in the towel**. Do not look at AI proving harnesses as the end of your craft; pick them up and use them to take mathematics, and the world, to the next level.

Your taste, your intuition for which abstractions matter, and your ability to spot when a formal statement misses the true heart of a problem are more valuable now than ever before. Source code rots, frameworks come and go, and software gets rewritten every five years. **Mathematics is everywhere — in physics, cryptography, biology, finance, and engineering — and it is far more foundational and enduring than any codebase we will ever write.**

What we are watching right now is not the finish line for human mathematics. It is just the beginning.

---

## Public Proof, Not Promises

Every claim and repository referenced in this article is public and independently inspectable:

- **Proof-Harness (`proof_harness`):** [github.com/dionyziuz/proof_harness](https://github.com/dionyziuz/proof_harness)
- **Erdős #243 (`PALOMAR-2026-12-11-000039`):** [Palomar Registry Entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039) · [GitHub Repo](https://github.com/dionyziuz/erdos243-palomar) · [DeepMind `formal-conjectures` PR #10232](https://github.com/google-deepmind/formal-conjectures/pull/10232) · [Wolfram MathWorld Citation](https://mathworld.wolfram.com/SylvestersSequence.html)
- **Erdős #257 (`PALOMAR-2026-12-16-000035`):** [Palomar Registry Entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000035) · [GitHub Repo](https://github.com/dionyziuz/erdos257-palomar) · [Wolfram MathWorld Citation](https://mathworld.wolfram.com/ErdosProblems.html)
- **Erdős #699 (`PALOMAR-2026-12-14-000063`):** [Palomar Registry Entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000063) · [GitHub Repo](https://github.com/dionyziuz/erdos699-palomar) · [Bloom's Erdős #699 Page](https://www.erdosproblems.com/699)
- **Quantum Tensor Entropy — Physics (`PALOMAR-2026-12-22-000047`):** [Palomar Registry Entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000047) · [GitHub Repo](https://github.com/dionyziuz/quantum-tensor-entropy-palomar)
- **Quantum Tensor QEC & qLDPC (Submitted Follow-Ups):** [Holographic QEC & JLMS Gap Repo](https://github.com/dionyziuz/quantum-tensor-qec-palomar) · [qLDPC Repo](https://github.com/dionyziuz/quantum-tensor-qldpc-palomar)
- **Palomar Registry:** [palomar-registry.org](https://palomar-registry.org)

---

*Suggested Medium Tags: `Generative AI`, `Mathematics`, `Open Source`, `Lean 4`, `AI Agents`*
