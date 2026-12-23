import Mathlib.Tactic.Ring
import Nicolian.Statements.Wave1

/-!
# Wave 1 Core Proofs (Zero `sorry`, Standard Axioms Only)

Kernel-verified foundational theorems for Wave 1. Additional Wave 1 theorems
(`PrimeBaseCollapseProp`, `SuperUnitPrimeUniversalProp`, Upper Wall `W_k(b)`,
and domain separation at `b = 273`) will land alongside `ceexp v4.2.0` completion.
-/

namespace Nicolian.Proofs

open Nicolian.Statements

/-- Papers 22 & 23: sub-unit reducibility iff `m * b^k` has a divisor strictly in `(m, b^k)`. -/
theorem subUnit_divisor_interval_iff : SubUnitDivisorIntervalProp := by
  intro b k m hm hmb
  constructor
  · rintro ⟨a, c, hma, hab, _, _, hac⟩
    exact ⟨a, hma, hab, c, hac.symm⟩
  · rintro ⟨a, hma, hab, c, hac⟩
    refine ⟨a, c, hma, hab, ?_, ?_, hac.symm⟩
    · by_contra hcm
      have hle : c ≤ m := Nat.le_of_not_lt hcm
      have h1 : a * c ≤ a * m := Nat.mul_le_mul_left a hle
      have h2 : a * m < b ^ k * m := Nat.mul_lt_mul_of_pos_right hab hm
      have h3 : b ^ k * m = m * b ^ k := Nat.mul_comm (b ^ k) m
      omega
    · by_contra hcb
      have hle : b ^ k ≤ c := Nat.le_of_not_lt hcb
      have h1 : m * b ^ k < a * b ^ k :=
        Nat.mul_lt_mul_of_pos_right hma (Nat.lt_trans hm hmb)
      have h2 : a * b ^ k ≤ a * c := Nat.mul_le_mul_left a hle
      omega

/-- Paper 23: super-unit reducibility iff `m * b^k` has a divisor strictly in `(b^k, m)`. -/
theorem superUnit_divisor_interval_iff : SuperUnitDivisorIntervalProp := by
  intro b k m hpos hbm
  constructor
  · rintro ⟨a, c, hba, ham, _, _, hac⟩
    exact ⟨a, hba, ham, c, hac.symm⟩
  · rintro ⟨a, hba, ham, c, hac⟩
    refine ⟨a, c, hba, ham, ?_, ?_, hac.symm⟩
    · by_contra hcb
      have hle : c ≤ b ^ k := Nat.le_of_not_lt hcb
      have h1 : a * c ≤ a * b ^ k := Nat.mul_le_mul_left a hle
      have h2 : a * b ^ k < m * b ^ k := Nat.mul_lt_mul_of_pos_right ham hpos
      omega
    · by_contra hcm
      have hle : m ≤ c := Nat.le_of_not_lt hcm
      have h1 : m * b ^ k < m * a :=
        Nat.mul_lt_mul_of_pos_left hba (Nat.lt_trans hpos hbm)
      have h2 : m * a = a * m := Nat.mul_comm m a
      have h3 : a * m ≤ a * c := Nat.mul_le_mul_left a hle
      omega

/-- Paper 22: every sub-unit irreducible `m ∈ D_k^(b)` (`b ≥ 2, k ≥ 1`) satisfies `b^(k-1) ≤ m`. -/
theorem subUnit_lower_bound : SubUnitLowerBoundProp := by
  intro b k m hb hk hirr
  rcases hirr with ⟨hm, _, hnotred⟩
  by_contra hlt
  have hmlt : m < b ^ (k - 1) := Nat.lt_of_not_le hlt
  have hbpos : 0 < b := by omega
  have hpowpos : 0 < b ^ (k - 1) := Nat.pow_pos hbpos
  have hbk : b ^ k = b ^ (k - 1) * b := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
  apply hnotred
  refine ⟨m * b, b ^ (k - 1), ?_, ?_, hmlt, ?_, ?_⟩
  · calc
      m = m * 1 := (Nat.mul_one m).symm
      _ < m * b := Nat.mul_lt_mul_of_pos_left (by omega) hm
  · rw [hbk]
    exact Nat.mul_lt_mul_of_pos_right hmlt hbpos
  · rw [hbk]
    calc
      b ^ (k - 1) = b ^ (k - 1) * 1 := (Nat.mul_one _).symm
      _ < b ^ (k - 1) * b := Nat.mul_lt_mul_of_pos_left (by omega) hpowpos
  · rw [hbk]
    ring

/-- Brahmagupta--Fibonacci norm preservation on `Int × Int` (group law of `S^1(Z[1/b])`). -/
theorem gauss_rotation_preserves_norm : GaussRotationPreservesNormProp := by
  intro x y u v
  unfold gaussMul
  ring

/-- The base-10 unit-circle orbit `((3 + 4i) / 5)^k` lies on `x^2 + y^2 = (5^k)^2` for every `k`. -/
theorem base10_circle_orbit_infinite : Base10CircleOrbitProp := by
  intro k
  induction k with
  | zero =>
    simp [base10CircleOrbit]
  | succ n ih =>
    have hnorm := gauss_rotation_preserves_norm (base10CircleOrbit n).1 (base10CircleOrbit n).2 3 4
    change (gaussMul (base10CircleOrbit n) (3, 4)).1 ^ 2 +
        (gaussMul (base10CircleOrbit n) (3, 4)).2 ^ 2 =
      ((5 : Int) ^ (n + 1)) ^ 2
    rw [hnorm, ih, pow_succ]
    ring

/-- Paper 20 (Theorem 5.1, face diagonals):
every Pythagorean triple `(x, y, z)` yields exact `R^{2,1}` Euler brick face diagonals. -/
theorem pythagorean_lorentz_brick : PythagoreanLorentzBrickProp := by
  intro x y z h
  refine ⟨?_, ?_, ?_⟩
  · calc
      (x * z) ^ 2 + (y * z) ^ 2 = (x ^ 2 + y ^ 2) * z ^ 2 := by ring
      _ = z ^ 2 * z ^ 2 := by rw [h]
      _ = (z ^ 2) ^ 2 := by ring
  · calc
      (x * z) ^ 2 - (x * y) ^ 2 = x ^ 2 * (z ^ 2 - y ^ 2) := by ring
      _ = x ^ 2 * (x ^ 2 + y ^ 2 - y ^ 2) := by rw [← h]
      _ = (x ^ 2) ^ 2 := by ring
  · calc
      (y * z) ^ 2 - (x * y) ^ 2 = y ^ 2 * (z ^ 2 - x ^ 2) := by ring
      _ = y ^ 2 * (x ^ 2 + y ^ 2 - x ^ 2) := by rw [← h]
      _ = (y ^ 2) ^ 2 := by ring

end Nicolian.Proofs
