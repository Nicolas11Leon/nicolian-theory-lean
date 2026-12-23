# Comparator Index of Formal Statements

Auditors can read every formal mathematical definition in [`Nicolian/Basic.lean`](../Nicolian/Basic.lean) and every statement target in `Nicolian/Statements/` without reading proof scripts.

| ID | Statement (`Prop`) | Manuscript / Source | Proof status | Lean proof |
| :--- | :--- | :--- | :--- | :--- |
| `W1.1` | `Nicolian.Statements.SubUnitDivisorIntervalProp` | Papers 22 & 23 (Theorem 1.1, sub-unit branch) | **Proved** | `Nicolian.Proofs.subUnit_divisor_interval_iff` |
| `W1.2` | `Nicolian.Statements.SuperUnitDivisorIntervalProp` | Paper 23 (Theorem 1.1, super-unit mirror) | **Proved** | `Nicolian.Proofs.superUnit_divisor_interval_iff` |
| `W1.3` | `Nicolian.Statements.SubUnitLowerBoundProp` | Paper 22 (lower cutoff $b^{k-1} \le m$) | **Proved** | `Nicolian.Proofs.subUnit_lower_bound` |
| `W1.4` | `Nicolian.Statements.GaussRotationPreservesNormProp` | Localized unit circle $S^1(\mathbb{Z}[1/b])$ | **Proved** | `Nicolian.Proofs.gauss_rotation_preserves_norm` |
| `W1.5` | `Nicolian.Statements.Base10CircleOrbitProp` | Base-10 unit-circle orbit $((3+4i)/5)^k$ | **Proved** | `Nicolian.Proofs.base10_circle_orbit_infinite` |
| `W1.6` | `Nicolian.Statements.PythagoreanLorentzBrickProp` | Paper 20 (Theorem 5.1, $\mathbb{R}^{2,1}$ face diagonals) | **Proved** | `Nicolian.Proofs.pythagorean_lorentz_brick` |
| `W1.7` | `Nicolian.Statements.PrimeBaseCollapseProp` | Paper 22 (Theorem 4.1, Prime-Base Collapse) | Queued (Wave 1) | — |
| `W1.8` | `Nicolian.Statements.SuperUnitPrimeUniversalProp` | Paper 23 (Super-unit prime universality) | Queued (Wave 1) | — |
