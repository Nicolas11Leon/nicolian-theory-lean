/-!
# Core Definitions for the Nicolian Theory Formalization

Pure, self-contained definitions for:
- Bounded-precision sub-unit base-`b` irreducibles `D_k^(b)` (Papers 16, 18, 22).
- Super-unit base-`b` irreducibles `M_k^(b)` across the unit mirror (Paper 23).
- Hereditary prefix-truncatable trees `T_k^(b)` (Paper 24).
- Modular power-residue operator `f_b(n) = b^n mod n` (Papers 4, 8, 19).
- Localized rational unit-circle points `S^1(Z[1/b])` and Gaussian rotation law.

All definitions here live in core Lean 4 so that external auditors can inspect
every formal statement without tracing deep library dependencies.
-/

namespace Nicolian

/-- Elementary primality predicate on `Nat`. -/
def IsNatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `n` is `b`-smooth: `n > 0` and every prime divisor of `n` divides `b`. -/
def IsBSmooth (b n : Nat) : Prop :=
  0 < n ∧ ∀ p : Nat, IsNatPrime p → p ∣ n → p ∣ b

/-- Sub-unit reducibility at base `b` and level `k`: `m * b^k = a * c` with `m < a, c < b^k`. -/
def IsSubUnitReducible (b k m : Nat) : Prop :=
  ∃ a c : Nat, m < a ∧ a < b ^ k ∧ m < c ∧ c < b ^ k ∧ a * c = m * b ^ k

/-- Bounded-precision sub-unit base-`b` irreducible `m ∈ D_k^(b)` (Papers 16, 18, 22). -/
def IsSubUnitIrreducible (b k m : Nat) : Prop :=
  0 < m ∧ m < b ^ k ∧ ¬ IsSubUnitReducible b k m

/-- Coprime sub-unit base-`b` irreducible `m ∈ D_k^(b),×`. -/
def IsSubUnitCoprimeIrreducible (b k m : Nat) : Prop :=
  IsSubUnitIrreducible b k m ∧ Nat.gcd m b = 1

/-- Super-unit reducibility at base `b` and level `k`: `m * b^k = a * c` with `b^k < a, c < m`. -/
def IsSuperUnitReducible (b k m : Nat) : Prop :=
  ∃ a c : Nat, b ^ k < a ∧ a < m ∧ b ^ k < c ∧ c < m ∧ a * c = m * b ^ k

/-- Super-unit base-`b` irreducible `m ∈ M_k^(b)` (Paper 23). -/
def IsSuperUnitIrreducible (b k m : Nat) : Prop :=
  b ^ k < m ∧ ¬ (b ∣ m) ∧ ¬ IsSuperUnitReducible b k m

/-- Coprime super-unit base-`b` irreducible `m ∈ M_k^(b),×`. -/
def IsSuperUnitCoprimeIrreducible (b k m : Nat) : Prop :=
  IsSuperUnitIrreducible b k m ∧ Nat.gcd m b = 1

/-- Hereditary prefix-truncatable irreducible `m ∈ T_k^(b)` (Paper 24). -/
def IsHereditaryIrreducible (b k m : Nat) : Prop :=
  0 < m ∧ m < b ^ k ∧
    ∀ j : Nat, 1 ≤ j → j ≤ k → IsSubUnitIrreducible b j (m / b ^ (k - j))

/-- Modular power-residue operator `f_b(n) = b^n mod n` (`0` at `n = 0`). -/
def modResidue (b n : Nat) : Nat :=
  if n = 0 then 0 else (b ^ n) % n

/-- Shift-sum dynamical operator `S_b(n) = n + f_b(n)`. -/
def shiftSum (b n : Nat) : Nat :=
  n + modResidue b n

/-- Integer representation of a rational point `(x / c, y / c)` on the unit circle `x^2 + y^2 = 1`. -/
def IsUnitCircleRational (x y : Int) (c : Nat) : Prop :=
  0 < c ∧ x ^ 2 + y ^ 2 = (c : Int) ^ 2

/-- Rational unit-circle point terminating in base `b`: `(x / c, y / c) ∈ S^1(Z[1/b])`. -/
def IsUnitCircleBaseTerminating (b : Nat) (x y : Int) (c : Nat) : Prop :=
  IsUnitCircleRational x y c ∧ IsBSmooth b c

/-- Gaussian integer addition on `Int × Int`. -/
def gaussAdd (p q : Int × Int) : Int × Int :=
  (p.1 + q.1, p.2 + q.2)

/-- Gaussian integer negation on `Int × Int`. -/
def gaussNeg (p : Int × Int) : Int × Int :=
  (-p.1, -p.2)

/-- Gaussian integer multiplication on `Int × Int`. -/
def gaussMul (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Gaussian integer square `z^2` on `Int × Int`. -/
def gaussSq (p : Int × Int) : Int × Int :=
  gaussMul p p

/-- Gaussian integer cube `z^3` on `Int × Int`. -/
def gaussCube (p : Int × Int) : Int × Int :=
  gaussMul (gaussSq p) p

/-- Gaussian norm `N(a + b i) = a^2 + b^2`. -/
def gaussNorm (p : Int × Int) : Int :=
  p.1 ^ 2 + p.2 ^ 2

/-- Gaussian integer power `z^k` on `Int × Int`. -/
def gaussPow (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => gaussMul (gaussPow z k) z

/-- Penney complex binary base `b = -1 + i` (`b^2 = -2i`, `N(b) = 2`). -/
def penneyBase : Int × Int :=
  (-1, 1)

/-- Sub-unit reducibility in `Z[i]` at Gaussian base `b` and level `k`:
`z * b^k = u * v` with `N(z) < N(u), N(v) < N(b^k)`. -/
def IsGaussianSubUnitReducible (b : Int × Int) (k : Nat) (z : Int × Int) : Prop :=
  ∃ u v : Int × Int,
    gaussNorm z < gaussNorm u ∧ gaussNorm u < gaussNorm (gaussPow b k) ∧
    gaussNorm z < gaussNorm v ∧ gaussNorm v < gaussNorm (gaussPow b k) ∧
    gaussMul u v = gaussMul z (gaussPow b k)

/-- Canonical base-10 unit-circle orbit `((3 + 4i) / 5)^k` (numerator pair at scale `5^k`). -/
def base10CircleOrbit : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => gaussMul (base10CircleOrbit k) (3, 4)

end Nicolian
