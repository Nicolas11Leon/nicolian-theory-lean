import Nicolian.Basic

/-!
# Wave 1 Comparator Statements

Standalone formal `Prop` statements for Wave 1 theorems (Papers 20, 22, 23, 24,
and the localized unit-circle group `S^1(Z[1/b])`).

Keeping statements as pure `Prop` definitions separates *what* is claimed from
*how* it is proved, with zero `sorry` anywhere in the repository.
-/

namespace Nicolian.Statements

/-- Papers 22 & 23 (Theorem 1.1, sub-unit branch):
for `0 < m < b^k`, sub-unit reducibility is equivalent to `m * b^k` admitting a divisor
strictly between `m` and `b^k`. -/
def SubUnitDivisorIntervalProp : Prop :=
  ∀ b k m : Nat, 0 < m → m < b ^ k →
    (IsSubUnitReducible b k m ↔ ∃ a : Nat, m < a ∧ a < b ^ k ∧ a ∣ m * b ^ k)

/-- Paper 23 (Theorem 1.1, super-unit branch):
for `0 < b^k < m`, super-unit reducibility is equivalent to `m * b^k` admitting a divisor
strictly between `b^k` and `m`. -/
def SuperUnitDivisorIntervalProp : Prop :=
  ∀ b k m : Nat, 0 < b ^ k → b ^ k < m →
    (IsSuperUnitReducible b k m ↔ ∃ a : Nat, b ^ k < a ∧ a < m ∧ a ∣ m * b ^ k)

/-- Paper 22 (lower cutoff):
every `m ∈ D_k^(b)` for `b ≥ 2` and `k ≥ 1` satisfies `b^(k - 1) ≤ m`. -/
def SubUnitLowerBoundProp : Prop :=
  ∀ b k m : Nat, 2 ≤ b → 1 ≤ k → IsSubUnitIrreducible b k m → b ^ (k - 1) ≤ m

/-- Paper 22 (Prime-Base Prime Preservation):
for every prime base `b` and level `k ≥ 1`, every prime `p` in `[b^(k-1), b^k)` belongs to
`D_k^(b)` (and conversely every `p ∈ D_k^(b)` lies in `[b^(k-1), b^k)`).
(Note: composite integers can fail in prime bases, e.g. `9 * 2^4 = 12 * 12` kills `9` in `D_4^(2)`.) -/
def PrimeBasePrimePreservationProp : Prop :=
  ∀ b k p : Nat, IsNatPrime b → 1 ≤ k → IsNatPrime p →
    (IsSubUnitIrreducible b k p ↔ b ^ (k - 1) ≤ p ∧ p < b ^ k)

/-- Paper 23 (Super-Unit Prime Universality):
every prime `p > b^k` (with `b ≥ 2, k ≥ 1`) belongs to `M_k^(b)`. -/
def SuperUnitPrimeUniversalProp : Prop :=
  ∀ b k p : Nat, 2 ≤ b → 1 ≤ k → IsNatPrime p → b ^ k < p →
    IsSuperUnitIrreducible b k p

/-- Unit circle `S^1(Z[1/b])` group-law norm preservation (Brahmagupta--Fibonacci identity). -/
def GaussRotationPreservesNormProp : Prop :=
  ∀ x y u v : Int,
    (gaussMul (x, y) (u, v)).1 ^ 2 + (gaussMul (x, y) (u, v)).2 ^ 2 =
      (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2)

/-- Base-10 unit-circle orbit `((3 + 4i) / 5)^k` yields exact terminating decimal circle points
at every scale `5^k` (`k : Nat`). -/
def Base10CircleOrbitProp : Prop :=
  ∀ k : Nat,
    (base10CircleOrbit k).1 ^ 2 + (base10CircleOrbit k).2 ^ 2 = ((5 : Int) ^ k) ^ 2

/-- Paper 20 (Theorem 5.1, face-diagonal identity):
every Pythagorean triple `(x, y, z)` yields a pseudo-Euclidean `R^{2,1}` Euler brick
`(a, b, c) = (x*z, y*z, x*y)` with exact integer face diagonals `(x^2, y^2, z^2)`. -/
def PythagoreanLorentzBrickProp : Prop :=
  ∀ x y z : Int, x ^ 2 + y ^ 2 = z ^ 2 →
    (x * z) ^ 2 + (y * z) ^ 2 = (z ^ 2) ^ 2 ∧
    (x * z) ^ 2 - (x * y) ^ 2 = (x ^ 2) ^ 2 ∧
    (y * z) ^ 2 - (x * y) ^ 2 = (y ^ 2) ^ 2

end Nicolian.Statements
