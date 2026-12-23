# Comparator Index of Formal Statements

Auditors can read every formal mathematical definition in [`Nicolian/Basic.lean`](../Nicolian/Basic.lean) and every statement target in `Nicolian/Statements/` without reading proof scripts.

## Wave 1 (`Nicolian/Statements/Wave1.lean` — 8/8 Proved)

| ID | Statement (`Prop`) | Manuscript / Source | Proof status | Lean proof |
| :--- | :--- | :--- | :--- | :--- |
| `W1.1` | `Nicolian.Statements.SubUnitDivisorIntervalProp` | Papers 22 & 23 (Theorem 1.1, sub-unit branch) | **Proved** | `Nicolian.Proofs.subUnit_divisor_interval_iff` |
| `W1.2` | `Nicolian.Statements.SuperUnitDivisorIntervalProp` | Paper 23 (Theorem 1.1, super-unit mirror) | **Proved** | `Nicolian.Proofs.superUnit_divisor_interval_iff` |
| `W1.3` | `Nicolian.Statements.SubUnitLowerBoundProp` | Paper 22 (lower cutoff $b^{k-1} \le m$) | **Proved** | `Nicolian.Proofs.subUnit_lower_bound` |
| `W1.4` | `Nicolian.Statements.GaussRotationPreservesNormProp` | Localized unit circle $S^1(\mathbb{Z}[1/b])$ | **Proved** | `Nicolian.Proofs.gauss_rotation_preserves_norm` |
| `W1.5` | `Nicolian.Statements.Base10CircleOrbitProp` | Base-10 unit-circle orbit $((3+4i)/5)^k$ | **Proved** | `Nicolian.Proofs.base10_circle_orbit_infinite` |
| `W1.6` | `Nicolian.Statements.PythagoreanLorentzBrickProp` | Paper 20 (Theorem 5.1, $\mathbb{R}^{2,1}$ face diagonals) | **Proved** | `Nicolian.Proofs.pythagorean_lorentz_brick` |
| `W1.7` | `Nicolian.Statements.PrimeBasePrimePreservationProp` | Paper 22 (prime-base preservation of primes) | **Proved** | `Nicolian.Proofs.primeBase_prime_preservation` |
| `W1.8` | `Nicolian.Statements.SuperUnitPrimeUniversalProp` | Paper 23 (super-unit prime universality) | **Proved** | `Nicolian.Proofs.superUnit_prime_universal` |

## Wave 2 (`Nicolian/Statements/Wave2.lean` — 12/12 Proved)

| ID | Statement (`Prop`) | Manuscript / Source | Proof status | Lean proof |
| :--- | :--- | :--- | :--- | :--- |
| `W2.1` | `Nicolian.Statements.PerfectPowerAnnihilationProp` | Perfect-power annihilation ($e \mid k \implies a^e \notin D_k^{(b)}$) | **Proved** | `Nicolian.Proofs.perfectPower_annihilation` |
| `W2.2` | `Nicolian.Statements.PrimePowerBarrierIrreducibleProp` | Arithmetic-derivative barrier family ($p^p \in D_{p+1}^{(p)}$) | **Proved** | `Nicolian.Proofs.primePower_barrier_irreducible` |
| `W2.3` | `Nicolian.Statements.SubUnitNearUnitTopProp` | Tree growth lemma ($b^j - 1 \in D_j^{(b)}$) | **Proved** | `Nicolian.Proofs.subUnit_near_unit_top_irreducible` |
| `W2.4` | `Nicolian.Statements.NearUnitKilledPrefixDivisibilityProp` | Tree exponent `1` divisibility engine ($b^j \mid uv,\; 1 \le u,v < r$) | **Proved** | `Nicolian.Proofs.nearUnit_killed_prefix_divisibility` |
| `W2.5` | `Nicolian.Statements.UniversalRibbonCongruenceProp` | Universal 3D hyperbolic ribbon law ($b^{2c} \equiv 1 \pmod m$) | **Proved** | `Nicolian.Proofs.universal_ribbon_mod_congruence` |
| `W2.6` | `Nicolian.Statements.ModResidueStrictDescentProp` | Strict descent of $f_b(n) = b^n \bmod n$ ($n \ge 1$) | **Proved** | `Nicolian.Proofs.modResidue_strict_descent` |
| `W2.7` | `Nicolian.Statements.ShiftSumExpelsCoprimePrimeProp` | 1-step prime expulsion in $S_b(n) = n + f_b(n)$ | **Proved** | `Nicolian.Proofs.shiftSum_expels_coprime_prime` |
| `W2.8` | `Nicolian.Statements.ShiftSumPreservesBaseValProp` | Monotonic base-valuation preservation in $S_b(n)$ | **Proved** | `Nicolian.Proofs.shiftSum_preserves_base_valuation` |
| `W2.9` | `Nicolian.Statements.GaussianDarkDiskProp` | Penney-Gaussian Dark Disk ($N(z) < 2^{k-1}$ in $D_k^{(-1+i)}$) | **Proved** | `Nicolian.Proofs.gaussian_dark_disk` |
| `W2.10` | `Nicolian.Statements.MordellNegSignBijectionProp` | 4th-unit bijection $E_d(\mathbb{Z}[i]) \leftrightarrow E_{-d}(\mathbb{Z}[i])$ | **Proved** | `Nicolian.Proofs.mordell_neg_sign_bijection` |
| `W2.11` | `Nicolian.Statements.MordellPenneyPeriod6Prop` | Penney Period-6 equivalence $E_z(\mathbb{Z}[i]) \leftrightarrow E_{8iz}(\mathbb{Z}[i])$ | **Proved** | `Nicolian.Proofs.mordell_penney_period6` |
| `W2.12` | `Nicolian.Statements.MordellImaginaryToRealCollapseProp` | Imaginary-to-real Mordell collapse $E_{ci}(\mathbb{Z}[i]) \leftrightarrow E_{8c}(\mathbb{Z}[i])$ | **Proved** | `Nicolian.Proofs.mordell_imaginary_to_real_collapse` |
