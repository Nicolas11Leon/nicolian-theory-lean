# Kernel Purity & Axiom Policy

Every proof merged into `nicolian-theory-lean` must satisfy four non-negotiable rules enforced automatically in CI (`.github/workflows/lean.yml` and `scripts/check_purity.py`):

1. **Zero `sorry` or `admit` anywhere in the repository.**
   Unproved targets are never stubbed with `sorry`. Instead, formal target claims live as pure `Prop` definitions inside `Nicolian/Statements/*.lean`, and each theorem is added to `Nicolian/Proofs/*.lean` only once a complete proof exists.
2. **Standard Lean foundations only.**
   Every proved theorem must be registered in `Nicolian/AxiomAudit.lean` and pass `#print axioms` using exclusively a subset of:
   - `propext`
   - `Classical.choice`
   - `Quot.sound`
   (or zero axioms for purely constructive `Nat`/`Int` proofs).
3. **No `native_decide`, `axiom`, `unsafe`, or `implemented_by`.**
   Finite computational certificates verified inside Lean must use kernel reduction (`decide`) or explicit algebraic witnesses — never `native_decide` (which introduces `Lean.ofReduceBool` and trusts the native compiler).
4. **Explicit external analytic hypotheses.**
   When an effective theorem in a companion manuscript relies on an external analytic number-theory bound not yet in Mathlib (for example, Pierre Dusart's explicit prime-gap bounds `arXiv:1002.0442` in Papers 22–23), the external inequality is stated as an **explicit hypothesis** of the Lean theorem rather than declared as a global `axiom`.
