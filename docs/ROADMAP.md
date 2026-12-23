# Formalization Roadmap (Waves 1–4)

This roadmap organizes the formalization of the proved theorems from the 25 companion manuscripts of [`copeland-erdos-expansions`](https://github.com/Nicolas11Leon/copeland-erdos-expansions) into four sequential waves ordered by Mathlib readiness and mathematical leverage.

**Execution cadence:** Local Mathlib formalization begins immediately after `ceexp v4.2.0` closes. Empirical diagnostics tagged `[emp]` remain in the deterministic Python/Rust verifiers (`verify_paper*.py`) and are explicitly out of scope for Lean.

---

## Wave 1 — Core Base-$b$ Irreducibles & Localized Unit Circle (Highest Priority)

Target manuscripts and verified Zenodo Concept DOIs:
- **Paper 22 (`LP26v`)** — *Prime-Purity Windows in Bounded-Precision Base-$b$ Irreducibles* · DOI [`10.5281/zenodo.25462441`](https://doi.org/10.5281/zenodo.25462441)
- **Paper 23 (`LP26w`)** — *Graded Base-$b$ Irreducibles Across the Unit Mirror* · DOI [`10.5281/zenodo.25511094`](https://doi.org/10.5281/zenodo.25511094)
- **Paper 24 (`LP26x`)** — *Bilateral Near-Unit Barriers, Hereditary Truncatable Trees, Cantor Primorial Exhaustion, and Bounded-Factorization Antiprimes* · DOI [`10.5281/zenodo.25511098`](https://doi.org/10.5281/zenodo.25511098)
- **Unit Circle $S^1(\mathbb{Z}[1/b])$** — Base-$b$ terminating rational points on $x^2 + y^2 = 1$

Planned modules (`Nicolian/Wave1/`):
1. `DivisorCriteria.lean` — Sub-unit and super-unit divisor-interval equivalences (**already proved** in `Wave1Core.lean`), plus $b$-smooth successor/predecessor laws.
2. `PrimeBaseCollapse.lean` — $D_k^{(b)} = U_k^{(b)} \iff b$ prime (Paper 22 Theorem 4.1) and super-unit prime universality (Paper 23).
3. `UpperWall.lean` — Sharp Universal Upper Wall $W_k(b) = \max_i p_i / \prod_{j < i} p_j^{k e_j}$ (Paper 23 Theorem 2.1).
4. `ScalingWindow.lean` — $p_1$-scaling-window certification of $(\theta^*(b), \Theta^*(b))$ (Paper 23 Proposition 4.3), prime-power branch identities (Papers 22–23 Theorems 4.6), and explicit prime-vs-coprime separation at $b = 273 = 3 \cdot 7 \cdot 13$ (Paper 24).
5. `HereditaryTrees.lean` — Prefix-truncatable tree closure $T_k^{(b)}$ and primorial barrier bounds (Paper 24).
6. `UnitCircleGroup.lean` — Rank dichotomy $S^1(\mathbb{Z}[1/b]) \simeq \mu_4 \times \mathbb{Z}^{\omega_{1 \bmod 4}(b)}$ (norm preservation & base-10 orbit **already proved** in `Wave1Core.lean`).

---

## Wave 2 — Modular Residue Operators, Teichmüller Lifts & Semiprime Zeros

Target manuscripts:
- **Paper 4 (`LP26d`)** · DOI [`10.5281/zenodo.25387827`](https://doi.org/10.5281/zenodo.25387827)
- **Paper 7 (`LP26g`)** · DOI [`10.5281/zenodo.25388300`](https://doi.org/10.5281/zenodo.25388300)
- **Paper 8 (`LP26h`)** · DOI [`10.5281/zenodo.25388623`](https://doi.org/10.5281/zenodo.25388623)
- **Paper 12 (`LP26l`)** · DOI [`10.5281/zenodo.25389812`](https://doi.org/10.5281/zenodo.25389812)
- **Paper 19 (`LP26s`)** · DOI [`10.5281/zenodo.25389840`](https://doi.org/10.5281/zenodo.25389840)
- **Paper 25 (`LP26y`)** · DOI [`10.5281/zenodo.25511101`](https://doi.org/10.5281/zenodo.25511101)

Planned theorems:
- Exact LTE valuation $v_p(b^{p^r} - \omega_p(b)) = v_p(b^{p-1} - 1) + r$ and Teichmüller digit extraction $g_b(p^r) = d_{r-1} p^{r-1}$ (Paper 8).
- Reciprocal congruence law $g_2(pq) = 0 \iff \operatorname{ord}_p(2) \mid (q - 2) \wedge \operatorname{ord}_q(2) \mid (p - 2)$ and triple modular obstruction (Paper 19).
- Fermat diagonal trap $d_{p,p} = 0$, CRT law $b^{pq} \equiv b^p \pmod{pq}$, Carmichael modular inverse law on HCN, and Liouville transcendence of $S_{\tau_2^{(b)}}$ via Roth/Liouville approximation (Paper 25).

---

## Wave 3 — $\tau_r$-Records, Unit-Fraction Perturbations & Formal Laurent Traps

Target manuscripts:
- **Papers 1–3 (`LP26`, `LP26b`, `LP26c`)** · Software/Paper 1 DOI [`10.5281/zenodo.24693622`](https://doi.org/10.5281/zenodo.24693622), Paper 3 DOI [`10.5281/zenodo.25389788`](https://doi.org/10.5281/zenodo.25389788)
- **Paper 16 (`LP26p`)** · DOI [`10.5281/zenodo.25399920`](https://doi.org/10.5281/zenodo.25399920)
- **Paper 18 (`LP26r`)** · DOI [`10.5281/zenodo.25402144`](https://doi.org/10.5281/zenodo.25402144)

Planned theorems:
- $(r+1)$-free exponent rigidity for $\tau_r$-records and Double-Primorial Theorem $n = p_k\# \cdot p_m\#$ for $r = 2$ (Paper 16).
- Doubly-exponential Lüroth trap invariant manifold $T_L^3(y(u)) = y(2u^2 - 1)$ and $2$-adic no-late-entry obstruction (Paper 3).
- Dual three-regime Pierce–Engel perturbation laws and formal Laurent jump/run dichotomy (Papers 1–2).
- Exact infinite coalescence vs. finite pseudo-coalescence ($b \equiv 4 \pmod 6$) (Paper 18).

---

## Wave 4 — Arithmetic Sphere Packings, Scaling Laws & Remaining Manuscripts

Target manuscripts:
- **Paper 20 (`LP26t`)** · DOI [`10.5281/zenodo.25389865`](https://doi.org/10.5281/zenodo.25389865) — Mod-$24$ odd-power extinction in Apollonian 2D, single-plane Eisenstein collapse in Soddy 3D, and Fermat–Euler descent for $\mathbb{R}^{2,1}$ Euler bricks (face-diagonal identity **already proved** in `Wave1Core.lean`).
- **Paper 21 (`LP26u`)** · DOI [`10.5281/zenodo.25389923`](https://doi.org/10.5281/zenodo.25389923) — Determinant-$b$ Möbius scaling law $b M_{01} - M_1$ and super-exponential power-tower transcendence.
- **Papers 6, 9, 10, 11, 13, 14, 15, 17** (`LP26f`, `LP26i`, `LP26j`, `LP26k`, `LP26m`, `LP26n`, `LP26o`, `LP26q`) — Algebraic, modular, and Diophantine theorems (`verify_paper*.py` covers all numerical/empirical tables).
