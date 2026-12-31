# Proof-Harness (`proof_harness`) 📐

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-Mathlib-blueviolet.svg)](lean-toolchain)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-11-000039.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-12-000071.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000071) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000035.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000035) [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-16-000039.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000039)

![Proof-Harness: Autonomous Lean 4 Formal Theorem Proving Harness](docs/assets/proof-harness-hero.png)

**Proof-Harness** is an open-source, **100% Lean 4-dedicated** autonomous formal theorem proving harness, campaign orchestrator, and self-hostable Web UI. Every candidate proof is machine-checked directly by the Lean 4 + Mathlib compiler with a deterministic 5-gate `#print axioms` purity audit (`0 sorry`, `0 admit`, `0` custom axioms).

> **Read the field guide:** [Climbing Sideways: How to Supervise AI Math Harnesses in the Age of Lean 4](https://medium.com/generative-ai/climbing-sideways-how-to-supervise-ai-math-harnesses-in-the-age-of-lean-4-6bed143acd4d) · [Scale the Model, Scale the Harness](https://generativeai.pub/scale-the-model-scale-the-harness-unlocking-a-2-leap-in-mathematical-reasoning-231314ab3ea7) — both published in *Generative AI* on Medium.

---

## 🌟 Flagship Formalized Results (Lean 4 + Mathlib, `0 sorry`)

Standalone, minimal-closure Lean 4 (`v4.35.0-rc2`) + Mathlib repositories with zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), `-DwarningAsError=true` clean builds, and companion arXiv-ready manuscripts:

1. **🥇 Base-2 Pseudoprimes, Reciprocal Orders of 2 & Carmichael Numbers (Joint with J. Perrenet):** [`dionyziuz/pseudoprimes-order2-palomar`](https://github.com/dionyziuz/pseudoprimes-order2-palomar)
   - **7 theorems (`8,243` lines, `0` warnings):** Formalizes J. Perrenet's (`Per26`) exponent-lossless $S_2 \to P_2$ transfer law, explicit $F_2(x) < 5\sqrt{x}/\log x$, an unconditional balanced-corridor shifted-semiprime relativization barrier, subexponential $\mathrm{KS}(\varepsilon)$ upper & $\mathrm{SP}$ lower bounds on $S_2(x)/P_2(x)$, an Olson $p$-group adaptation of AGP (1994) for Carmichael numbers $C(x) \ge x^{B_0-\varepsilon}$, and conditional $\mathrm{FS}(\theta \le 1/3)$ / Erdős closure for Murty–Srinivasan.
2. **🥈 Erdős Problem #243 — Sylvester / Reciprocal Irrationality (Approved on Palomar Registry):** [`dionyziuz/erdos243-palomar`](https://github.com/dionyziuz/erdos243-palomar) · [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-11-000039.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039)
   - **Approved & publicly registered (`PALOMAR-2026-12-11-000039`):** Unconditional, elementary theorems pushing beyond Erdős–Straus (1964) — positive-variation & coprimality dichotomies, single-step Sylvester lock-in & exponential repulsion, and a sharp `[1/2, 3/2)` Aho–Sloane phase transition discovered via lateral pivoting (Cycles 62–74). **Cited by [Wolfram MathWorld](https://mathworld.wolfram.com/SylvestersSequence.html)** (Jongsma 2026).
3. **🥉 Erdős Problem #257 — Divergent-Reciprocal Lambert Subseries:** [`dionyziuz/erdos257-palomar`](https://github.com/dionyziuz/erdos257-palomar)
   - **15 pure-Mathlib theorems (`4,253` lines, `0` warnings):** Three elementary irrationality engines (cyclotomic prime-window $Q_D$-invariance without Dirichlet $L$-functions, orthogonal cofinite prime parity-flip for $\omega/\Omega$, and general-base $P$-smooth divisible gaps) plus twelve applications. **Cited by [Wolfram MathWorld](https://mathworld.wolfram.com/ErdosProblems.html)**. Erdős #263 variants: [formal-conjectures PR #10724](https://github.com/google-deepmind/formal-conjectures/pull/10724), approved Dec 31, 2026 and awaiting merge.
4. **Exploratory Verified Lean 4 Archive (`0 sorry`, Mathlib-only, standard axioms):** Browse the full catalog of standalone libraries in [`verified_proofs/README.md`](verified_proofs/README.md).

---

## 🚀 Quickstart

### 1. Install Dependencies
```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -e .
cp .env.example .env  # Configure your OpenAI-compatible LLM endpoint & Lean 4 toolchain
```

### 2. Launch the Self-Hostable Lean 4 Web UI + Campaign Manager
```bash
# Production / multi-user mode with Google Sign-In + Per-User BYOK keys:
GOOGLE_CLIENT_ID="your-google-oauth-client-id.apps.googleusercontent.com" \
PROOF_HARNESS_SESSION_SECRET="$(openssl rand -hex 32)" \
PROOF_HARNESS_KEY_SECRET="$(openssl rand -hex 32)" \
./scripts/start_web.sh

# Local single-user dev bypass (no Google OAuth required):
DISABLE_AUTH=1 HOST=127.0.0.1 PORT=8055 ./scripts/start_web.sh
```
Open `http://127.0.0.1:8055` to sign in with Google, configure per-user **BYOK (`low` / `medium` / `high`)** LLM presets (stored in SQLite WAL), launch campaigns, steer proofs live with the **Proof Pulse & Human-Expert Steering Studio**, search the **Palomar Registry** directly from the cockpit, and **Package & Publish to Palomar** (Palomar-native preflight checklist, 1-click `.zip` download, or ephemeral-PAT GitHub push).

| Environment Variable | Default | Purpose |
| :--- | :--- | :--- |
| `HOST` / `PORT` | `127.0.0.1` / `8055` | Web server bind address and port. |
| `GOOGLE_CLIENT_ID` | *(empty)* | Google Identity Services (`gsi/client`) OAuth Client ID for `/api/auth/google`. |
| `PROOF_HARNESS_SESSION_SECRET` | *(ephemeral)* | HMAC-SHA256 secret signing `HttpOnly` `SameSite=Lax` session cookies. |
| `PROOF_HARNESS_KEY_SECRET` | *(empty)* | Optional server key encrypting per-user BYOK API keys at rest in SQLite. |
| `PROOF_HARNESS_DB_PATH` | `data/web_workspaces/proof_harness.db` | SQLite WAL database path for `users`, `user_tier_keys`, and `campaigns` ownership. |
| `PROOF_HARNESS_PUBLIC_URL` | *(request base URL)* | Optional public URL advertised in the Muse-compatible A2A Agent Card (`/.well-known/agent.json`). |
| `PROOF_HARNESS_ADMIN_EMAILS` | *(empty)* | Optional comma-separated admin emails (exempt from 1-active-campaign guardrail). |
| `DISABLE_AUTH` | `0` | Set to `1` for local dev/test bypass with a mock local developer account. |

### 3. CLI Commands (`proof-harness`)
```bash
# Prove a Lean 4 theorem from a statement or file
proof-harness lean --problem-file examples/my_conjecture.lean --output proof.lean

# Deterministically verify any existing .lean file (5-gate compiler + #print axioms audit)
proof-harness lean --verify-only verified_proofs/MyTheorem.lean

# Run the pre-cycle-1 Challenge.lean & TestLemmas.lean preflight gate
proof-harness preflight --work-dir /path/to/campaign

# Tree-shake unreachable declarations from a long-running Verified_Library.lean
proof-harness treeshake /path/to/campaign/Verified_Library.lean --dry-run
```

---

## 🏗️ Lean 4 Architecture

| Component | Module(s) | Purpose |
| :--- | :--- | :--- |
| **Lean 4 Prover & Kernel** | `core_engine/lean_prover.py`, `core_engine/lean_runner.py`, `core_engine/judging/lean_judge.py` | Multi-turn `LeanProver`, `LeanKernel`, 5-gate compiler audit, `#print axioms` purity check, surgical patching, and checkpoint/resume. |
| **Campaign Orchestrator & Web UI** | `core_engine/campaign_runner.py`, `web_api/server.py`, `web_ui/` | FastAPI + single-page Web UI for launching, monitoring, steering, and tree-shaking multi-cycle Lean 4 campaigns. |
| **Long-Horizon Guards & Preflight** | `core_engine/lean_harness_guards.py`, `scripts/preflight_challenge.py`, `scripts/launch_tier.sh` | Signature-drift detection, failure triage, obstruction ledger, computational witness briefings, and pre-cycle-1 `Challenge.lean` verification. |
| **Subgoal Cache & Diversity Branching** | `core_engine/subgoal_cache.py`, `core_engine/diversity_brancher.py`, `core_engine/evolve_value.py` | SQLite goal-signature cache for auto-filling `sorry` subgoals, stall-triggered lateral branching, and evolutionary witness/constant discovery. |
| **Automatic Tree-Shaker** | `core_engine/tree_shaker.py` | BFS reachability pruning for large `Verified_Library.lean` files with verbatim shared-pack preservation and atomic `lake env lean` rollback protection. |
| **Palomar Registry Integration** | `core_engine/palomar_search.py`, `core_engine/reference_lib.py` | Search, cite, and ground Lean 4 proofs against verified Palomar Registry libraries with attribution tracking. |
| **Symbolic Scratchpad & CoALA Memory** | `core_engine/kernel.py`, `core_engine/math_tools.py`, `core_engine/memory.py`, `core_engine/llm_client.py` | Persistent sandboxed Python scratchpad (`SymPy`, `Z3`, `mpmath`, `NetworkX`) for empirical conjecture testing alongside TurboVec procedural/episodic memory. |

---

## 🧪 Running Tests

```bash
.venv/bin/pytest -v tests/
```

---

## 📚 Technical Articles & Examples

- **Long-Horizon Lean 4 Supervision:** [`docs/articles/climbing-sideways-how-ai-harnesses-discover-new-math.md`](docs/articles/climbing-sideways-how-ai-harnesses-discover-new-math.md)
- **Harness Scaling Dynamics:** [`docs/articles/the-2x-law-of-cognitive-scaffolding.md`](docs/articles/the-2x-law-of-cognitive-scaffolding.md)
- **Bounded Mathematical Reasoning:** [`docs/articles/stop-thinking-forever-the-architecture-of-bounded-mathematical-reasoning.md`](docs/articles/stop-thinking-forever-the-architecture-of-bounded-mathematical-reasoning.md)
- **Deterministic Kernel Architecture:** [`docs/articles/how-an-agent-harness-unlocks-llm-math-reasoning.md`](docs/articles/how-an-agent-harness-unlocks-llm-math-reasoning.md)
- **Runnable Examples:** [`examples/`](examples/)

## License

MIT License — see [LICENSE](LICENSE).
