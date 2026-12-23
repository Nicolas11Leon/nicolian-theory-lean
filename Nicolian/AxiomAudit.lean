import Nicolian.Proofs.Wave1Core
import Nicolian.Proofs.Wave2Core

/-!
# Kernel Axiom Audit

Audits every proved theorem in `Nicolian.Proofs` (Wave 1 `W1.1`–`W1.8` and
Wave 2 `W2.1`–`W2.12`) so CI can verify that only standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`) — or zero axioms at all — appear,
with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

-- Wave 1 (`W1.1`–`W1.8`)
#print axioms Nicolian.Proofs.subUnit_divisor_interval_iff
#print axioms Nicolian.Proofs.superUnit_divisor_interval_iff
#print axioms Nicolian.Proofs.subUnit_lower_bound
#print axioms Nicolian.Proofs.primeBase_prime_preservation
#print axioms Nicolian.Proofs.superUnit_prime_universal
#print axioms Nicolian.Proofs.gauss_rotation_preserves_norm
#print axioms Nicolian.Proofs.base10_circle_orbit_infinite
#print axioms Nicolian.Proofs.pythagorean_lorentz_brick

-- Wave 2 (`W2.1`–`W2.12`)
#print axioms Nicolian.Proofs.perfectPower_annihilation
#print axioms Nicolian.Proofs.primePower_barrier_irreducible
#print axioms Nicolian.Proofs.subUnit_near_unit_top_irreducible
#print axioms Nicolian.Proofs.nearUnit_killed_prefix_divisibility
#print axioms Nicolian.Proofs.universal_ribbon_mod_congruence
#print axioms Nicolian.Proofs.modResidue_strict_descent
#print axioms Nicolian.Proofs.shiftSum_expels_coprime_prime
#print axioms Nicolian.Proofs.shiftSum_preserves_base_valuation
#print axioms Nicolian.Proofs.gaussian_dark_disk
#print axioms Nicolian.Proofs.mordell_neg_sign_bijection
#print axioms Nicolian.Proofs.mordell_penney_period6
#print axioms Nicolian.Proofs.mordell_imaginary_to_real_collapse
