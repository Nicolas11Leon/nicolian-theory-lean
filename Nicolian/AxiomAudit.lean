import Nicolian.Proofs.Wave1Core

/-!
# Kernel Axiom Audit

Audits every proved theorem in `Nicolian.Proofs` so CI can verify that only
standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) — or
zero axioms at all — appear, with zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

#print axioms Nicolian.Proofs.subUnit_divisor_interval_iff
#print axioms Nicolian.Proofs.superUnit_divisor_interval_iff
#print axioms Nicolian.Proofs.subUnit_lower_bound
#print axioms Nicolian.Proofs.gauss_rotation_preserves_norm
#print axioms Nicolian.Proofs.base10_circle_orbit_infinite
#print axioms Nicolian.Proofs.pythagorean_lorentz_brick
