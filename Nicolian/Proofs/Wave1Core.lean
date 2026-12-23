import Mathlib.Tactic.Ring
import Nicolian.Statements.Wave1

/-!
# Wave 1 Core Proofs (Zero `sorry`, Standard Axioms Only)

Complete kernel-verified proofs for all 8 Wave 1 statements (`W1.1`–`W1.8`),
plus reusable elementary arithmetic helpers (`prime_dvd_mul`, `dvd_prime_pow`)
built purely in core Lean 4 + `Mathlib.Tactic.Ring`.
-/

namespace Nicolian.Proofs

open Nicolian.Statements

/-! ### Reusable Core Arithmetic Helpers -/

theorem nat_le_of_dvd_pos {a n : Nat} (hn : 0 < n) (h : a ∣ n) : a ≤ n := by
  rcases h with ⟨k, rfl⟩
  have hk : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hn
    simp at hn
  calc
    a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * k := Nat.mul_le_mul_left a hk

theorem nat_pow_le_pow_right {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + t := ⟨n - m, by omega⟩
  rw [Nat.pow_add]
  have ht : 1 ≤ a ^ t := Nat.pow_pos (by omega)
  calc
    a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ m * a ^ t := Nat.mul_le_mul_left (a ^ m) ht

private theorem prime_dvd_mul_aux :
    ∀ n : Nat, ∀ p x y : Nat, IsNatPrime p → x ≤ n → 0 < x → x < p → p ∣ x * y → p ∣ y := by
  intro n
  induction n with
  | zero =>
    intro p x y _ hxn hxpos _ _
    omega
  | succ n ih =>
    intro p x y hp hxn hxpos hxp hdvd
    by_cases hx1 : x = 1
    · subst hx1
      simpa using hdvd
    · have hr_lt : p % x < x := Nat.mod_lt p hxpos
      have hdiv : x * (p / x) + p % x = p := Nat.div_add_mod p x
      have hr_pos : 0 < p % x := by
        by_contra h0
        have hxdvdp : x ∣ p := ⟨p / x, by omega⟩
        rcases hp.2 x hxdvdp with h1 | h2 <;> omega
      have hp_pos : 0 < p := by rcases hp with ⟨h2, _⟩; omega
      have hdvd_rem : p ∣ (p % x) * y := by
        rcases hdvd with ⟨k, hk⟩
        have h1 : p * y = (x * y) * (p / x) + (p % x) * y := by
          calc
            p * y = (x * (p / x) + p % x) * y := by rw [hdiv]
            _ = (x * y) * (p / x) + (p % x) * y := by ring
        rw [hk] at h1
        have hassoc : (p * k) * (p / x) = p * (k * (p / x)) := by ring
        have hkle : k * (p / x) ≤ y := by
          by_contra hgt
          have hlt : p * y < p * (k * (p / x)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
          omega
        obtain ⟨t, ht⟩ : ∃ t, y = k * (p / x) + t := ⟨y - k * (p / x), by omega⟩
        refine ⟨t, ?_⟩
        have h3 : p * y = p * (k * (p / x)) + p * t := by rw [ht]; ring
        omega
      exact ih p (p % x) y hp (by omega) hr_pos (Nat.lt_trans hr_lt hxp) hdvd_rem

/-- Euclid's Lemma for `IsNatPrime`, proved self-contained in core Lean 4. -/
theorem prime_dvd_mul {p x y : Nat} (hp : IsNatPrime p) (h : p ∣ x * y) : p ∣ x ∨ p ∣ y := by
  by_cases hpx : p ∣ x
  · exact Or.inl hpx
  · right
    have hp_pos : 0 < p := by rcases hp with ⟨h2, _⟩; omega
    have hdiv : p * (x / p) + x % p = x := Nat.div_add_mod x p
    have hr_pos : 0 < x % p := by
      by_contra h0
      apply hpx
      exact ⟨x / p, by omega⟩
    have hr_lt : x % p < p := Nat.mod_lt x hp_pos
    have hdvd_rem : p ∣ (x % p) * y := by
      rcases h with ⟨k, hk⟩
      have h1 : x * y = p * ((x / p) * y) + (x % p) * y := by
        calc
          x * y = (p * (x / p) + x % p) * y := by rw [hdiv]
          _ = p * ((x / p) * y) + (x % p) * y := by ring
      rw [hk] at h1
      have hkle : (x / p) * y ≤ k := by
        by_contra hgt
        have hlt : p * k < p * ((x / p) * y) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
        omega
      obtain ⟨t, ht⟩ : ∃ t, k = (x / p) * y + t := ⟨k - (x / p) * y, by omega⟩
      refine ⟨t, ?_⟩
      have h2 : p * k = p * ((x / p) * y) + p * t := by rw [ht]; ring
      omega
    exact prime_dvd_mul_aux (x % p) p (x % p) y hp (Nat.le_refl _) hr_pos hr_lt hdvd_rem

/-- Every divisor of a prime power `p^n` is a prime power `p^i` (`i ≤ n`). -/
theorem dvd_prime_pow {p n a : Nat} (hp : IsNatPrime p) (h : a ∣ p ^ n) :
    ∃ i, i ≤ n ∧ a = p ^ i := by
  induction n generalizing a with
  | zero =>
    rcases h with ⟨c, hc⟩
    have ha1 : a = 1 := by
      have hc1 : a * c = 1 := by simpa using hc.symm
      by_contra hne
      by_cases ha0 : a = 0
      · rw [ha0] at hc1; simp at hc1
      · have hcpos : 1 ≤ c := by
          by_contra hc0
          have hc0' : c = 0 := by omega
          rw [hc0'] at hc1; simp at hc1
        have hle : a * 1 ≤ a * c := Nat.mul_le_mul_left a hcpos
        omega
    exact ⟨0, Nat.le_refl 0, by simpa using ha1⟩
  | succ n ih =>
    have hp_pos : 0 < p := by rcases hp with ⟨h2, _⟩; omega
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', rfl⟩
      have hdvd' : a' ∣ p ^ n := by
        rcases h with ⟨c, hc⟩
        rw [Nat.pow_succ] at hc
        have h2 : p * (a' * c) = p * p ^ n := by
          calc
            p * (a' * c) = (p * a') * c := by ring
            _ = p ^ n * p := hc.symm
            _ = p * p ^ n := by ring
        have h3 : a' * c = p ^ n := by
          by_contra hne
          by_cases hlt : a' * c < p ^ n
          · have := Nat.mul_lt_mul_of_pos_left hlt hp_pos; omega
          · have := Nat.mul_lt_mul_of_pos_left (show p ^ n < a' * c by omega) hp_pos; omega
        exact ⟨c, h3.symm⟩
      rcases ih hdvd' with ⟨i, hin, rfl⟩
      refine ⟨i + 1, by omega, ?_⟩
      rw [Nat.pow_succ]
      ring
    · rcases h with ⟨c, hc⟩
      have hpc : p ∣ c := by
        have hdvd_ac : p ∣ a * c := ⟨p ^ n, by rw [hc.symm, Nat.pow_succ]; ring⟩
        rcases prime_dvd_mul hp hdvd_ac with h1 | h2
        · exact False.elim (hpa h1)
        · exact h2
      rcases hpc with ⟨c', rfl⟩
      have hdvd' : a ∣ p ^ n := by
        rw [Nat.pow_succ] at hc
        have h2 : p * (a * c') = p * p ^ n := by
          calc
            p * (a * c') = a * (p * c') := by ring
            _ = p ^ n * p := hc.symm
            _ = p * p ^ n := by ring
        have h3 : a * c' = p ^ n := by
          by_contra hne
          by_cases hlt : a * c' < p ^ n
          · have := Nat.mul_lt_mul_of_pos_left hlt hp_pos; omega
          · have := Nat.mul_lt_mul_of_pos_left (show p ^ n < a * c' by omega) hp_pos; omega
        exact ⟨c', h3.symm⟩
      rcases ih hdvd' with ⟨i, hin, rfl⟩
      exact ⟨i, by omega, rfl⟩

/-! ### Wave 1 Theorems (`W1.1`–`W1.8`) -/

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

/-- Paper 22 (`W1.7`): in any prime base `b`, a prime `p` lies in `D_k^(b)` iff `b^(k-1) ≤ p < b^k`. -/
theorem primeBase_prime_preservation : PrimeBasePrimePreservationProp := by
  intro b k p hb hk hp
  have hb2 : 2 ≤ b := hb.1
  have hp2 : 2 ≤ p := hp.1
  constructor
  · intro hirr
    exact ⟨subUnit_lower_bound b k p hb2 hk hirr, hirr.2.1⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨by omega, hhi, ?_⟩
    rintro ⟨a, c, hpa, hab, hpc, hcb, hac⟩
    have hbk : b ^ k = b ^ (k - 1) * b := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
    have hpdvd : p ∣ a * c := ⟨b ^ k, hac.symm⟩
    rcases prime_dvd_mul hp hpdvd with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have htc : t * c = b ^ k := by
        have h1 : p * (t * c) = p * b ^ k := by
          calc
            p * (t * c) = (p * t) * c := by ring
            _ = p * b ^ k := hac
        by_contra hne
        by_cases hlt : t * c < b ^ k
        · have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < p); omega
        · have := Nat.mul_lt_mul_of_pos_left (show b ^ k < t * c by omega) (by omega : 0 < p); omega
      rcases dvd_prime_pow hb ⟨c, htc.symm⟩ with ⟨i, _, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; simp at hpa
      · have hbi : b ≤ b ^ i := by
          have : b ^ 1 ≤ b ^ i := nat_pow_le_pow_right (by omega) (by omega)
          simpa using this
        have h1 : b ^ (k - 1) * b ≤ p * b := Nat.mul_le_mul_right b hlo
        have h2 : p * b ≤ p * b ^ i := Nat.mul_le_mul_left p hbi
        rw [hbk] at hab
        omega
    · have hat : a * t = b ^ k := by
        have h1 : p * (a * t) = p * b ^ k := by
          calc
            p * (a * t) = a * (p * t) := by ring
            _ = p * b ^ k := hac
        by_contra hne
        by_cases hlt : a * t < b ^ k
        · have := Nat.mul_lt_mul_of_pos_left hlt (by omega : 0 < p); omega
        · have := Nat.mul_lt_mul_of_pos_left (show b ^ k < a * t by omega) (by omega : 0 < p); omega
      rcases dvd_prime_pow hb ⟨a, by rw [Nat.mul_comm, hat]⟩ with ⟨i, _, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; simp at hpc
      · have hbi : b ≤ b ^ i := by
          have : b ^ 1 ≤ b ^ i := nat_pow_le_pow_right (by omega) (by omega)
          simpa using this
        have h1 : b ^ (k - 1) * b ≤ p * b := Nat.mul_le_mul_right b hlo
        have h2 : p * b ≤ p * b ^ i := Nat.mul_le_mul_left p hbi
        rw [hbk] at hcb
        omega

/-- Paper 23 (`W1.8`): every prime `p > b^k` (`b ≥ 2, k ≥ 1`) belongs to the mirror `M_k^(b)`. -/
theorem superUnit_prime_universal : SuperUnitPrimeUniversalProp := by
  intro b k p hb hk hp hlt
  refine ⟨hlt, ?_, ?_⟩
  · intro hbdvd
    have hble : b ≤ b ^ k := by
      have : b ^ 1 ≤ b ^ k := nat_pow_le_pow_right (by omega) hk
      simpa using this
    rcases hp.2 b hbdvd with h1 | h2 <;> omega
  · rintro ⟨a, c, hba, hap, hbc, hcp, hac⟩
    have hpdvd : p ∣ a * c := ⟨b ^ k, hac.symm⟩
    have hbkpos : 0 < b ^ k := Nat.pow_pos (by omega)
    rcases prime_dvd_mul hp hpdvd with hpa | hpc
    · have := nat_le_of_dvd_pos (Nat.lt_trans hbkpos hba) hpa
      omega
    · have := nat_le_of_dvd_pos (Nat.lt_trans hbkpos hbc) hpc
      omega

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
