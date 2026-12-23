import Nicolian.Basic

/-!
# Wave 2 Comparator Statements

Standalone formal `Prop` statements for Wave 2 theorems discovered and audited
in the post-Paper-25 multi-branch campaign:
- Perfect-power annihilation (`e ∣ k`) and arithmetic-derivative barrier family `p^p ∈ D_{p+1}^(p)`.
- Hereditary tree `T_k^(b)` near-unit survival (`b^j - 1 ∈ D_j^(b)`) and killed-prefix divisibility
  engine (`b^j ∣ u * v` with `1 ≤ u, v < r_j`) behind the exact tree exponent `1` theorem.
- Complete universal hyperbolic ribbon congruence law (`b^(2c) ≡ 1 [MOD c_perp]`).
- Exact descent, prime expulsion, and `p`-adic valuation preservation of `f_b` and `S_b(n) = n + f_b(n)`.
- Complex Penney frontier: Gaussian Dark Disk in `D_k^(-1+i)` and exact Mordell curve isomorphisms
  over `Z[i]` (`E_d ≅ E_{-d}`, Penney Period-6 `E_z ≅ E_{8iz}`, and imaginary-to-real collapse
  `E_{ci} ≅ E_{8c}`).
-/

namespace Nicolian.Statements

/-- Perfect-Power Annihilation Theorem:
whenever `e ∣ k` (`k = e * h`, `e ≥ 2`, `h ≥ 1`, `b ≥ 2`), no `e`-th power `a^e`
with `1 ≤ a < b^h` belongs to `D_k^(b)`. -/
def PerfectPowerAnnihilationProp : Prop :=
  ∀ b e h a : Nat, 2 ≤ b → 2 ≤ e → 1 ≤ h → 1 ≤ a → a < b ^ h →
    ¬ IsSubUnitIrreducible b (e * h) (a ^ e)

/-- Infinite Fixed-Point Barrier Family:
for every prime `p`, `p^p` sits on the lower barrier `p^(p+1) / p` and belongs to `D_{p+1}^(p)`. -/
def PrimePowerBarrierIrreducibleProp : Prop :=
  ∀ p : Nat, IsNatPrime p → IsSubUnitIrreducible p (p + 1) (p ^ p)

/-- Near-unit top element survival: `b^j - 1 ∈ D_j^(b)` for all `b ≥ 2` and `j ≥ 1`. -/
def SubUnitNearUnitTopProp : Prop :=
  ∀ b j : Nat, 2 ≤ b → 1 ≤ j → IsSubUnitIrreducible b j (b ^ j - 1)

/-- Near-unit killed-prefix divisibility engine (core of the Tree Growth Exponent `1` theorem):
if `b^j - r` (`1 ≤ r < b^j`) is sub-unit reducible at `(b, j)`, then there exist `1 ≤ u, v < r`
satisfying `b^j ∣ u * v` and `r * b^j + u * v = (u + v) * b^j`. -/
def NearUnitKilledPrefixDivisibilityProp : Prop :=
  ∀ b j r : Nat, 1 ≤ r → r < b ^ j → IsSubUnitReducible b j (b ^ j - r) →
    ∃ u v : Nat, 1 ≤ u ∧ u < r ∧ 1 ≤ v ∧ v < r ∧
      b ^ j ∣ u * v ∧ r * b ^ j + u * v = (u + v) * b ^ j

/-- Universal Hyperbolic Ribbon Congruence Law:
if `b^(2c) ≡ 1 [MOD m]`, then for every odd integer `q = 2t + 1`, `b^(c * q) ≡ b^c [MOD m]`. -/
def UniversalRibbonCongruenceProp : Prop :=
  ∀ b c m t : Nat, b ^ (2 * c) % m = 1 % m →
    b ^ (c * (2 * t + 1)) % m = b ^ c % m

/-- Strict descent of `f_b(n) = b^n mod n`: for all `n ≥ 1`, `f_b(n) < n` (zero positive fixed points). -/
def ModResidueStrictDescentProp : Prop :=
  ∀ b n : Nat, 1 ≤ n → modResidue b n < n

/-- Shift-sum 1-step prime expulsion:
for `S_b(n) = n + f_b(n)` (`n ≥ 1`), every prime `q ∣ n` coprime to `b` (`¬ q ∣ b`) satisfies `¬ q ∣ S_b(n)`. -/
def ShiftSumExpelsCoprimePrimeProp : Prop :=
  ∀ b n q : Nat, 1 ≤ n → IsNatPrime q → q ∣ n → ¬ (q ∣ b) → ¬ (q ∣ shiftSum b n)

/-- Shift-sum monotonic base-valuation preservation:
every prime power `p^e ∣ n` with `p ∣ b` (`p ≥ 2`) also divides `S_b(n) = n + f_b(n)`. -/
def ShiftSumPreservesBaseValProp : Prop :=
  ∀ b n p e : Nat, 2 ≤ p → p ∣ b → p ^ e ∣ n → p ^ e ∣ shiftSum b n

/-- Penney-Gaussian Dark Disk Theorem:
in base `b = -1 + i ∈ Z[i]` (`N(b) = 2`), every nonzero `z ∈ Z[i]` with `N(z) < 2^(k-1)`
(`|z / b^k| < 1 / sqrt(2)`) is sub-unit reducible at level `k ≥ 2`. -/
def GaussianDarkDiskProp : Prop :=
  ∀ (k : Nat) (z : Int × Int), 2 ≤ k → 0 < gaussNorm z → gaussNorm z < (2 : Int) ^ (k - 1) →
    IsGaussianSubUnitReducible penneyBase k z

/-- 4th-Unit Ring Bijection on Mordell Curves over `Z[i]`:
`(x, y) ↦ (-x, -i y)` gives an exact bijection `E_d(Z[i]) ↔ E_{-d}(Z[i])`. -/
def MordellNegSignBijectionProp : Prop :=
  ∀ d x y : Int × Int,
    gaussSq y = gaussAdd (gaussCube x) d ↔
      gaussSq (gaussMul (0, -1) y) = gaussAdd (gaussCube (gaussNeg x)) (gaussNeg d)

/-- Penney Period-6 Isomorphism on Mordell Curves over `Z[i]`:
since `(-1 + i)^6 = 8i`, `(x, y) ↦ (-2i x, (2 + 2i) y)` gives an exact equivalence
`E_z(Z[i]) ↔ E_{8iz}(Z[i])` on scaled integral models. -/
def MordellPenneyPeriod6Prop : Prop :=
  ∀ z x y : Int × Int,
    gaussSq y = gaussAdd (gaussCube x) z ↔
      gaussSq (gaussMul (2, 2) y) =
        gaussAdd (gaussCube (gaussMul (0, -2) x)) (gaussMul (0, 8) z)

/-- Imaginary-to-Real Mordell Collapse over `Z[i]`:
`(x, y) ↦ (2i x, (2 - 2i) y)` collapses the pure-imaginary curve `y^2 = x^3 + c i`
identically to the real Mordell curve `Y^2 = X^3 + 8 c`. -/
def MordellImaginaryToRealCollapseProp : Prop :=
  ∀ (c : Int) (x y : Int × Int),
    gaussSq y = gaussAdd (gaussCube x) (0, c) ↔
      gaussSq (gaussMul (2, -2) y) =
        gaussAdd (gaussCube (gaussMul (0, 2) x)) (8 * c, 0)

end Nicolian.Statements
