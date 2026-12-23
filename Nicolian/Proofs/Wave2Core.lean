import Mathlib.Tactic.Ring
import Nicolian.Statements.Wave2
import Nicolian.Proofs.Wave1Core

/-!
# Wave 2 Core Proofs (Zero `sorry`, Standard Axioms Only)

Kernel-verified proofs for all 12 Wave 2 statements (`W2.1`–`W2.12`) covering:
- Perfect-power annihilation (`e ∣ k`) and the infinite barrier fixed-point family `p^p ∈ D_{p+1}^(p)`.
- Near-unit survival `b^j - 1 ∈ D_j^(b)` and killed-prefix divisibility `b^j ∣ u * v`.
- Universal hyperbolic ribbon congruence law `b^(2c) ≡ 1 [MOD m]`.
- Exact descent, prime expulsion, and `p`-adic valuation monotonicity of `f_b` and `S_b`.
- Penney-Gaussian Dark Disk in `Z[i]` and exact Mordell curve equivalences over `Z[i]`.
-/

namespace Nicolian.Proofs

open Nicolian.Statements

/-! ### Private Elementary Helpers -/

private theorem nat_pow_lt_pow_left {a c : Nat} :
    ∀ n : Nat, 1 ≤ n → a < c → a ^ n < c ^ n := by
  intro n
  induction n with
  | zero =>
    intro h1 _
    omega
  | succ m ih =>
    intro _ hac
    by_cases hm : m = 0
    · subst hm
      simpa using hac
    · have hih : a ^ m < c ^ m := ih (by omega) hac
      have hcpos : 0 < c := by omega
      have hcpow : 0 < c ^ m := Nat.pow_pos hcpos
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        a ^ m * a ≤ c ^ m * a := Nat.mul_le_mul_right a (Nat.le_of_lt hih)
        _ < c ^ m * c := Nat.mul_lt_mul_of_pos_left hac hcpow

private theorem le_pow_of_two_le (p : Nat) (hp : 2 ≤ p) : ∀ e : Nat, e ≤ p ^ e := by
  intro e
  induction e with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ p ^ m := Nat.pow_pos (by omega)
    have hmul : p ^ m * 2 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp
    omega

private theorem pow_dvd_pow_of_le {a m n : Nat} (h : m ≤ n) : a ^ m ∣ a ^ n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = m + t := ⟨n - m, by omega⟩
  exact ⟨a ^ t, Nat.pow_add a m t⟩

private theorem pow_dvd_pow_of_dvd_base {p b : Nat} (h : p ∣ b) : ∀ e : Nat, p ^ e ∣ b ^ e := by
  rcases h with ⟨k, rfl⟩
  intro e
  refine ⟨k ^ e, ?_⟩
  induction e with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    ring

private theorem dvd_of_dvd_add_left {d a b : Nat} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases h1 with ⟨_, ha⟩
    rcases h2 with ⟨_, hab⟩
    simp at ha hab
    exact ⟨0, by omega⟩
  · rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    have hkle : k1 ≤ k2 := by
      by_contra hgt
      have hlt : d * k2 < d * k1 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    obtain ⟨t, ht⟩ : ∃ t, k2 = k1 + t := ⟨k2 - k1, by omega⟩
    refine ⟨t, ?_⟩
    have h3 : d * k2 = d * k1 + d * t := by rw [ht]; ring
    omega

private theorem prime_dvd_of_dvd_pow {q b : Nat} (hq : IsNatPrime q) :
    ∀ n : Nat, q ∣ b ^ n → q ∣ b := by
  intro n
  induction n with
  | zero =>
    intro h1
    have hqle : q ≤ 1 := nat_le_of_dvd_pos (by omega) (by simpa using h1)
    rcases hq with ⟨hq2, _⟩
    omega
  | succ m ih =>
    intro h
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hq h with hm | hb
    · exact ih hm
    · exact hb

private theorem mul_mod_eq {x y x' y' m : Nat}
    (hx : x % m = x' % m) (hy : y % m = y' % m) : (x * y) % m = (x' * y') % m := by
  rw [Nat.mul_mod, hx, hy, ← Nat.mul_mod]

private theorem gaussMul_assoc (a b c : Int × Int) :
    gaussMul (gaussMul a b) c = gaussMul a (gaussMul b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  simp only [gaussMul, Prod.mk.injEq]
  constructor <;> ring

private theorem gaussMul_comm (a b : Int × Int) : gaussMul a b = gaussMul b a := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  simp only [gaussMul, Prod.mk.injEq]
  constructor <;> ring

private theorem gaussNorm_mul (a b : Int × Int) :
    gaussNorm (gaussMul a b) = gaussNorm a * gaussNorm b := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  exact gauss_rotation_preserves_norm x y u v

private theorem gaussNorm_penneyPow : ∀ n : Nat, gaussNorm (gaussPow penneyBase n) = (2 : Int) ^ n := by
  intro n
  induction n with
  | zero =>
    simp [gaussPow, gaussNorm]
  | succ m ih =>
    have hp2 : gaussNorm penneyBase = 2 := by simp [gaussNorm, penneyBase]
    rw [gaussPow, gaussNorm_mul, ih, hp2, pow_succ]

private theorem int_cancel_eight {a b : Int} (h : 8 * a = 8 * b) : a = b := by omega
private theorem int_cancel_neg_eight {a b : Int} (h : (-8) * a = (-8) * b) : a = b := by omega
private theorem int_cancel_neg_one {a b : Int} (h : -a = -b) : a = b := by omega
private theorem eq_via {a b p q : Int} (hpq : p = q) (ha : a = p) (hb : q = b) : a = b :=
  ha.trans (hpq.trans hb)

/-! ### Wave 2 Theorems (`W2.1`–`W2.12`) -/

/-- `W2.1` — Perfect-Power Annihilation Theorem (audited factorization `(a^(e-1) b^h)(a b^((e-1)h))`). -/
theorem perfectPower_annihilation : PerfectPowerAnnihilationProp := by
  intro b e h a hb he hh ha halt hirr
  rcases hirr with ⟨_, _, hnotred⟩
  obtain ⟨r, rfl⟩ : ∃ r, e = r + 2 := ⟨e - 2, by omega⟩
  have hbh_pos : 0 < b ^ h := Nat.pow_pos (by omega)
  have hapow_pos : 0 < a ^ (r + 1) := Nat.pow_pos (by omega)
  have hbr_pos : 0 < b ^ ((r + 1) * h) := Nat.pow_pos (by omega)
  have hpow_lt : a ^ (r + 1) < (b ^ h) ^ (r + 1) := nat_pow_lt_pow_left (r + 1) (by omega) halt
  have hpow_eq : (b ^ h) ^ (r + 1) = b ^ ((r + 1) * h) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow_tot : b ^ h * b ^ ((r + 1) * h) = b ^ ((r + 2) * h) := by
    rw [← Nat.pow_add]
    have hexp : h + (r + 1) * h = (r + 2) * h := by ring
    rw [hexp]
  apply hnotred
  refine ⟨a ^ (r + 1) * b ^ h, a * b ^ ((r + 1) * h), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.pow_succ]
    exact Nat.mul_lt_mul_of_pos_left halt hapow_pos
  · calc
      a ^ (r + 1) * b ^ h < (b ^ h) ^ (r + 1) * b ^ h :=
        Nat.mul_lt_mul_of_pos_right hpow_lt hbh_pos
      _ = b ^ ((r + 1) * h) * b ^ h := by rw [hpow_eq]
      _ = b ^ h * b ^ ((r + 1) * h) := Nat.mul_comm _ _
      _ = b ^ ((r + 2) * h) := hpow_tot
  · calc
      a ^ (r + 2) = a ^ (r + 1) * a := Nat.pow_succ a (r + 1)
      _ = a * a ^ (r + 1) := Nat.mul_comm _ _
      _ < a * (b ^ h) ^ (r + 1) := Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)
      _ = a * b ^ ((r + 1) * h) := by rw [hpow_eq]
  · calc
      a * b ^ ((r + 1) * h) < b ^ h * b ^ ((r + 1) * h) :=
        Nat.mul_lt_mul_of_pos_right halt hbr_pos
      _ = b ^ ((r + 2) * h) := hpow_tot
  · calc
      (a ^ (r + 1) * b ^ h) * (a * b ^ ((r + 1) * h))
        = (a ^ (r + 1) * a) * (b ^ h * b ^ ((r + 1) * h)) := by ring
      _ = a ^ (r + 2) * b ^ ((r + 2) * h) := by rw [← Nat.pow_succ, hpow_tot]

/-- `W2.2` — Infinite Fixed-Point Barrier Family: `p^p ∈ D_{p+1}^(p)` for every prime `p`. -/
theorem primePower_barrier_irreducible : PrimePowerBarrierIrreducibleProp := by
  intro p hp
  have hp2 : 2 ≤ p := hp.1
  have hppos : 0 < p := by omega
  have hpp_pos : 0 < p ^ p := Nat.pow_pos hppos
  have hpp_lt : p ^ p < p ^ (p + 1) := by
    rw [Nat.pow_succ]
    calc
      p ^ p = p ^ p * 1 := (Nat.mul_one _).symm
      _ < p ^ p * p := Nat.mul_lt_mul_of_pos_left (by omega) hpp_pos
  refine ⟨hpp_pos, hpp_lt, ?_⟩
  rintro ⟨a, c, hpa, hap, _, _, hac⟩
  have hprod : p ^ p * p ^ (p + 1) = p ^ (p + (p + 1)) := (Nat.pow_add p p (p + 1)).symm
  have hadvd : a ∣ p ^ (p + (p + 1)) := ⟨c, by rw [← hprod, ← hac]⟩
  rcases dvd_prime_pow hp hadvd with ⟨i, _, rfl⟩
  by_cases hi : i ≤ p
  · have hle : p ^ i ≤ p ^ p := nat_pow_le_pow_right (by omega) hi
    omega
  · have hle : p ^ (p + 1) ≤ p ^ i := nat_pow_le_pow_right (by omega) (by omega)
    omega

/-- `W2.3` — Near-unit top element survival: `b^j - 1 ∈ D_j^(b)` for all `b ≥ 2, j ≥ 1`. -/
theorem subUnit_near_unit_top_irreducible : SubUnitNearUnitTopProp := by
  intro b j hb hj
  have hge2 : 2 ≤ b ^ j := by
    have h1 : b ≤ b ^ j := by
      have := nat_pow_le_pow_right (by omega : 1 ≤ b) hj
      simpa using this
    exact Nat.le_trans hb h1
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨a, _, hlo, hhi, _, _, _⟩
  omega

/-- `W2.4` — Near-unit killed-prefix divisibility engine (`b^j ∣ u * v`, `1 ≤ u, v < r`). -/
theorem nearUnit_killed_prefix_divisibility : NearUnitKilledPrefixDivisibilityProp := by
  intro b j r hr hrb hred
  rcases hred with ⟨a, c, hma, hab, hmc, hcb, hac⟩
  let u := b ^ j - a
  let v := b ^ j - c
  have hu1 : 1 ≤ u := by omega
  have hur : u < r := by omega
  have hv1 : 1 ≤ v := by omega
  have hvr : v < r := by omega
  have ha : a + u = b ^ j := by omega
  have hc : c + v = b ^ j := by omega
  have hm : (b ^ j - r) + r = b ^ j := by omega
  have h1 : a * c + u * b ^ j + v * b ^ j = b ^ j * b ^ j + u * v := by
    calc
      a * c + u * b ^ j + v * b ^ j
        = a * c + u * (c + v) + (a + u) * v := by rw [ha, hc]; ring
      _ = (a + u) * (c + v) + u * v := by ring
      _ = b ^ j * b ^ j + u * v := by rw [ha, hc]
  have h2 : (b ^ j - r) * b ^ j + r * b ^ j = b ^ j * b ^ j := by
    calc
      (b ^ j - r) * b ^ j + r * b ^ j = ((b ^ j - r) + r) * b ^ j := by ring
      _ = b ^ j * b ^ j := by rw [hm]
  have h3 : (u + v) * b ^ j = u * b ^ j + v * b ^ j := by ring
  have hEq : r * b ^ j + u * v = (u + v) * b ^ j := by omega
  have hbj_pos : 0 < b ^ j := by omega
  have hrle : r ≤ u + v := by
    by_contra hgt
    have hlt : (u + v) * b ^ j < r * b ^ j := Nat.mul_lt_mul_of_pos_right (by omega) hbj_pos
    omega
  obtain ⟨q, hq⟩ : ∃ q, u + v = r + q := ⟨u + v - r, by omega⟩
  have h4 : (u + v) * b ^ j = r * b ^ j + b ^ j * q := by rw [hq]; ring
  have hdvd : b ^ j ∣ u * v := ⟨q, by omega⟩
  exact ⟨u, v, hu1, hur, hv1, hvr, hdvd, hEq⟩

/-- `W2.5` — Universal Hyperbolic Ribbon Congruence Law (`b^(2c) ≡ 1 [MOD m]`). -/
theorem universal_ribbon_mod_congruence : UniversalRibbonCongruenceProp := by
  intro b c m t hbase
  induction t with
  | zero =>
    simp
  | succ k ih =>
    have hexp : c * (2 * (k + 1) + 1) = c * (2 * k + 1) + 2 * c := by ring
    rw [hexp, Nat.pow_add]
    have hstep := mul_mod_eq ih hbase
    simpa using hstep

/-- `W2.6` — Strict descent of `f_b(n) = b^n mod n` on `n ≥ 1`. -/
theorem modResidue_strict_descent : ModResidueStrictDescentProp := by
  intro b n hn
  have hne : n ≠ 0 := by omega
  have hmod : modResidue b n = b ^ n % n := by simp [modResidue, hne]
  rw [hmod]
  exact Nat.mod_lt (b ^ n) (by omega)

/-- `W2.7` — Shift-sum 1-step prime expulsion for `S_b(n) = n + f_b(n)` (`n ≥ 1`). -/
theorem shiftSum_expels_coprime_prime : ShiftSumExpelsCoprimePrimeProp := by
  intro b n q hn hq hqn hqb hqs
  have hne : n ≠ 0 := by omega
  have hqs' : q ∣ n + b ^ n % n := by
    simpa [shiftSum, modResidue, hne] using hqs
  have hqmod : q ∣ b ^ n % n := dvd_of_dvd_add_left hqn hqs'
  have hdiv : n * (b ^ n / n) + b ^ n % n = b ^ n := Nat.div_add_mod (b ^ n) n
  have hqmul : q ∣ n * (b ^ n / n) := by
    rcases hqn with ⟨k, hk⟩
    exact ⟨k * (b ^ n / n), by rw [hk]; ring⟩
  have hqpow : q ∣ b ^ n := by
    rcases hqmul with ⟨k1, hk1⟩
    rcases hqmod with ⟨k2, hk2⟩
    refine ⟨k1 + k2, ?_⟩
    have hsum : q * (k1 + k2) = q * k1 + q * k2 := by ring
    omega
  exact hqb (prime_dvd_of_dvd_pow hq n hqpow)

/-- `W2.8` — Shift-sum monotonic base-valuation preservation (`p ∣ b, p^e ∣ n → p^e ∣ S_b(n)`). -/
theorem shiftSum_preserves_base_valuation : ShiftSumPreservesBaseValProp := by
  intro b n p e hp hpb hpen
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨0, by simp [shiftSum, modResidue]⟩
  · have hn_pos : 0 < n := by omega
    have hpe_le_n : p ^ e ≤ n := nat_le_of_dvd_pos hn_pos hpen
    have he_le_pe : e ≤ p ^ e := le_pow_of_two_le p hp e
    have he_le_n : e ≤ n := Nat.le_trans he_le_pe hpe_le_n
    have h1 : p ^ e ∣ b ^ e := pow_dvd_pow_of_dvd_base hpb e
    have h2 : b ^ e ∣ b ^ n := pow_dvd_pow_of_le he_le_n
    have hpe_bn : p ^ e ∣ b ^ n := by
      rcases h1 with ⟨k1, hk1⟩
      rcases h2 with ⟨k2, hk2⟩
      exact ⟨k1 * k2, by rw [hk2, hk1]; ring⟩
    have hdiv : n * (b ^ n / n) + b ^ n % n = b ^ n := Nat.div_add_mod (b ^ n) n
    have hpe_mul : p ^ e ∣ n * (b ^ n / n) := by
      rcases hpen with ⟨k, hk⟩
      exact ⟨k * (b ^ n / n), by rw [hk]; ring⟩
    have hpe_mod : p ^ e ∣ b ^ n % n := by
      rw [← hdiv] at hpe_bn
      exact dvd_of_dvd_add_left hpe_mul hpe_bn
    have hpe_sum : p ^ e ∣ n + b ^ n % n := by
      rcases hpen with ⟨k1, hk1⟩
      rcases hpe_mod with ⟨k2, hk2⟩
      refine ⟨k1 + k2, ?_⟩
      have : p ^ e * (k1 + k2) = p ^ e * k1 + p ^ e * k2 := by ring
      omega
    simpa [shiftSum, modResidue, hn0] using hpe_sum

/-- `W2.9` — Penney-Gaussian Dark Disk Theorem (`N(z) < 2^(k-1) → reducible in D_k^(-1+i)`). -/
theorem gaussian_dark_disk : GaussianDarkDiskProp := by
  intro k z hk hzpos hzlt
  have hnk : gaussNorm (gaussPow penneyBase k) = (2 : Int) ^ k := gaussNorm_penneyPow k
  have hnk1 : gaussNorm (gaussPow penneyBase (k - 1)) = (2 : Int) ^ (k - 1) :=
    gaussNorm_penneyPow (k - 1)
  have h2k : (2 : Int) ^ k = (2 : Int) ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hp2 : gaussNorm penneyBase = 2 := by simp [gaussNorm, penneyBase]
  have hu_norm : gaussNorm (gaussMul z penneyBase) = gaussNorm z * 2 := by
    rw [gaussNorm_mul, hp2]
  have hpow_eq : gaussPow penneyBase k = gaussMul (gaussPow penneyBase (k - 1)) penneyBase := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rfl
  refine ⟨gaussMul z penneyBase, gaussPow penneyBase (k - 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_norm]; omega
  · rw [hu_norm, hnk, h2k]; omega
  · rw [hnk1]; exact hzlt
  · rw [hnk1, hnk, h2k]
    omega
  · calc
      gaussMul (gaussMul z penneyBase) (gaussPow penneyBase (k - 1))
        = gaussMul z (gaussMul penneyBase (gaussPow penneyBase (k - 1))) := gaussMul_assoc _ _ _
      _ = gaussMul z (gaussMul (gaussPow penneyBase (k - 1)) penneyBase) := by
            rw [gaussMul_comm penneyBase _]
      _ = gaussMul z (gaussPow penneyBase k) := by rw [← hpow_eq]

/-- `W2.10` — 4th-Unit Ring Bijection `E_d(Z[i]) ↔ E_{-d}(Z[i])` via `(x, y) ↦ (-x, -i y)`. -/
theorem mordell_neg_sign_bijection : MordellNegSignBijectionProp := by
  intro d x y
  rcases d with ⟨d1, d2⟩
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [gaussSq, gaussCube, gaussAdd, gaussNeg, gaussMul, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact eq_via (congrArg Neg.neg h1) (by ring) (by ring)
    · exact eq_via (congrArg Neg.neg h2) (by ring) (by ring)
  · rintro ⟨h1, h2⟩
    constructor
    · exact int_cancel_neg_one (eq_via h1 (by ring) (by ring))
    · exact int_cancel_neg_one (eq_via h2 (by ring) (by ring))

/-- `W2.11` — Penney Period-6 Mordell Equivalence `E_z(Z[i]) ↔ E_{8iz}(Z[i])`. -/
theorem mordell_penney_period6 : MordellPenneyPeriod6Prop := by
  intro z x y
  rcases z with ⟨z1, z2⟩
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [gaussSq, gaussCube, gaussAdd, gaussMul, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact eq_via (congrArg (fun t : Int => (-8) * t) h2) (by ring) (by ring)
    · exact eq_via (congrArg (fun t : Int => 8 * t) h1) (by ring) (by ring)
  · rintro ⟨h1, h2⟩
    constructor
    · exact int_cancel_eight (eq_via h2 (by ring) (by ring))
    · exact int_cancel_neg_eight (eq_via h1 (by ring) (by ring))

/-- `W2.12` — Imaginary-to-Real Mordell Collapse `E_{ci}(Z[i]) ↔ E_{8c}(Z[i])`. -/
theorem mordell_imaginary_to_real_collapse : MordellImaginaryToRealCollapseProp := by
  intro c x y
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [gaussSq, gaussCube, gaussAdd, gaussMul, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact eq_via (congrArg (fun t : Int => 8 * t) h2) (by ring) (by ring)
    · exact eq_via (congrArg (fun t : Int => (-8) * t) h1) (by ring) (by ring)
  · rintro ⟨h1, h2⟩
    constructor
    · exact int_cancel_neg_eight (eq_via h2 (by ring) (by ring))
    · exact int_cancel_eight (eq_via h1 (by ring) (by ring))

end Nicolian.Proofs
