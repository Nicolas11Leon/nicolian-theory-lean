# nicolian-theory-lean

[![Lean 4 Build & Axiom Audit](https://github.com/Nicolas11Leon/nicolian-theory-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Nicolas11Leon/nicolian-theory-lean/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0004--0498--426X-A6CE39.svg)](https://orcid.org/0009-0004-0498-426X)

Machine-checked **Lean 4 / Mathlib** formalization of proved theorems from the companion research suite in [`copeland-erdos-expansions`](https://github.com/Nicolas11Leon/copeland-erdos-expansions) (`ceexp`), by **Nicolás León Parra**.

> **Project status:** Foundation established and kernel-verified in CI (**6 foundational theorems proved**, zero `sorry`, standard Lean axioms only). Full Wave 1–4 formalization is scheduled to begin locally right after `ceexp v4.2.0` closes.

---

## Architecture & Independent Auditability

To make independent verification effortless for mathematicians:

1. **Comparator-style separation:**
   - [`Nicolian/Basic.lean`](Nicolian/Basic.lean) defines every mathematical object directly in core Lean 4 (`D_k^(b)`, `M_k^(b)`, `T_k^(b)`, `f_b(n)`, `S^1(Z[1/b])`).
   - [`Nicolian/Statements/`](Nicolian/Statements/) lists every formal claim as a standalone `Prop` — readable in minutes without stepping through proof tactics.
   - [`Nicolian/Proofs/`](Nicolian/Proofs/) contains complete, zero-`sorry` proofs of those `Prop`s.
2. **Automated kernel axiom gate:**
   - Every push and PR runs [`scripts/check_purity.py`](scripts/check_purity.py) (rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, and `unsafe`) followed by `lake build` and `#print axioms` verification in [`Nicolian/AxiomAudit.lean`](Nicolian/AxiomAudit.lean).
   - See [`docs/AXIOM_POLICY.md`](docs/AXIOM_POLICY.md) and [`docs/STATEMENTS_INDEX.md`](docs/STATEMENTS_INDEX.md).

---

## Current Formalization Scope

| Wave | Scope (all 25 papers `P1`–`P25` covered) | Status |
| :--- | :--- | :--- |
| **Core (Live)** | Sub-unit & super-unit divisor-interval equivalences (P22–P23), lower cutoff $b^{k-1} \le m$ (P22), Gaussian norm law & infinite base-10 unit-circle orbit $S^1(\mathbb{Z}[1/10])$, $\mathbb{R}^{2,1}$ Pythagorean Euler brick face-diagonal identity (P20 T5.1) | **6/6 proved & audited in CI** |
| **Wave 1** | **P22, P23, P24** (`LP26v`–`LP26x`) + $S^1(\mathbb{Z}[1/b])$: Prime-Base Collapse, Sharp Upper Wall $W_k(b)$, $p_1$-scaling certificates, $b = 273$ separation, rank dichotomy | Queued (post-`ceexp v4.2.0`) |
| **Wave 2** | **P4, P7, P8, P12, P19, P25** (`LP26d`, `LP26g`, `LP26h`, `LP26l`, `LP26s`, `LP26y`) + Mordell Period-6 law: LTE Teichmüller extraction, reciprocal $g_2(pq) = 0$ congruences, HCN Carmichael law, $S_{\tau_2^{(b)}}$ transcendence | Planned |
| **Wave 3** | **P1, P2, P3, P5, P16, P18** (`LP26`–`LP26c`, `LP26e`, `LP26p`, `LP26r`): $\tau_r$ Double-Primorial Theorem, Lüroth trap, Pierce–Engel perturbation laws, interval certification soundness, coalescence | Planned |
| **Wave 4** | **P6, P9, P10, P11, P13, P14, P15, P17, P20, P21** (`LP26f`, `LP26i`–`LP26k`, `LP26m`–`LP26o`, `LP26q`, `LP26t`, `LP26u`): Richaud–Degert, sigma–delta, LCM extinction, multiplicative Fibonacci, root chains, Borwein/$\mathbb{F}_2$ corners, radical embeddings, zero-padding, sphere packings, Möbius scaling | Planned |

Full **25-paper** catalog (`P1` through `P25`) with exact target Lean modules and verified Zenodo DOIs: [`docs/ROADMAP.md`](docs/ROADMAP.md).

---

## Local Setup (when ready to build locally)

Requirements: [`elan`](https://github.com/leanprover/elan) (Lean 4 toolchain manager) and ~5 GB free disk space for the precompiled Mathlib `v4.37.1` `.olean` cache.

```bash
# 1. Fetch precompiled Mathlib olean cache (avoids compiling Mathlib from scratch)
lake exe cache get

# 2. Build all modules
lake build

# 3. Verify zero sorry/extra axioms
python3 scripts/check_purity.py
lake env lean Nicolian/AxiomAudit.lean
```

---

## Companion Repository & Citation

- **Exact arithmetic engine (`ceexp`) & 25 manuscripts:** [Nicolas11Leon/copeland-erdos-expansions](https://github.com/Nicolas11Leon/copeland-erdos-expansions) · Concept DOI [`10.5281/zenodo.24693622`](https://doi.org/10.5281/zenodo.24693622)
- **Author:** Nicolás León Parra · ORCID [`0009-0004-0498-426X`](https://orcid.org/0009-0004-0498-426X) · License: [MIT](LICENSE)
- Formal citation metadata: [`CITATION.cff`](CITATION.cff)
