# nicolian-theory-lean

[![Lean 4 Build & Axiom Audit](https://github.com/Nicolas11Leon/nicolian-theory-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Nicolas11Leon/nicolian-theory-lean/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.37.1-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0004--0498--426X-A6CE39.svg)](https://orcid.org/0009-0004-0498-426X)

Machine-checked **Lean 4 / Mathlib** formalization of proved theorems from the companion research suite in [`copeland-erdos-expansions`](https://github.com/Nicolas11Leon/copeland-erdos-expansions) (`ceexp`), by **Nicolás León Parra**.

> **Project status:** **20 theorems proved and kernel-audited in CI** (**8/8 Wave 1** + **12/12 Wave 2**, zero `sorry`, standard Lean axioms only). Full formalization of the remaining deep analytic and 25-paper backlog continues post-`ceexp v4.2.0`.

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
| **Wave 1 (Live)** | **8/8 proved**: Sub-unit & super-unit divisor-interval equivalences (P22–P23), lower cutoff $b^{k-1} \le m$ (P22), prime-base prime preservation (P22), super-unit prime universality (P23), Gaussian norm law & infinite base-10 unit-circle orbit $S^1(\mathbb{Z}[1/10])$, $\mathbb{R}^{2,1}$ Pythagorean Euler brick face-diagonal identity (P20 T5.1) | **8/8 proved & audited in CI** |
| **Wave 2 (Live)** | **12/12 proved**: Perfect-power annihilation ($e \mid k$), arithmetic-derivative barrier family $p^p \in D_{p+1}^{(p)}$, near-unit survival & killed-prefix divisibility engine ($T_k^{(b)}$ exponent `1`), universal 3D ribbon law $b^{2c} \equiv 1 \pmod m$, $f_b$ strict descent & $S_b(n) = n + f_b(n)$ prime expulsion / valuation preservation, Penney-Gaussian Dark Disk in $\mathbb{Z}[i]$, and exact Mordell equivalences ($E_d \leftrightarrow E_{-d}$, Period-6 $E_z \leftrightarrow E_{8iz}$, collapse $E_{ci} \leftrightarrow E_{8c}$) | **12/12 proved & audited in CI** |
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
