import Mathlib

/- UNCOMPILED COMPOSITION.
Requires CertificateSeparable, CertificateBoundsFast, PacketLeafSemantics,
SeparableLeafSemantics and StepSemantics. Existing executable definitions and
Numeric4 are unchanged. -/

namespace FleetCertificate

/-- Try the inexpensive separable token cover, then the shorter checked
    sub-divisor dynamic program. -/
def leafOKTieredFast (composite : ℕ → Bool) (s : State) : Bool :=
  leafOKSeparable composite s || leafOKFast composite s

/-- Optional recursive evaluator. A proof may instead compose children and leaf
    certificates explicitly, avoiding unnecessary cap attempts at branch nodes. -/
def searchTieredFast (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOKTieredFast composite) (children composite) fuel s

theorem leafOKTieredFast_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOKTieredFast composite s = true) : ¬ Counterexample s := by
  have cases : leafOKSeparable composite s = true ∨ leafOKFast composite s = true := by
    simpa only [leafOKTieredFast, Bool.or_eq_true] using accepted
  rcases cases with separable | fallback
  · exact leafOKSeparable_sound composite sound s separable
  · exact leafOKFast_sound composite sound s fallback

theorem searchTieredFast_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (fuel : ℕ) (s : State)
    (accepted : searchTieredFast composite fuel s = true) : ¬ Counterexample s := by
  exact close_sound Counterexample (leafOKTieredFast composite) (children composite)
    (leafOKTieredFast_sound composite sound) (children_sound composite sound)
    fuel s accepted

end FleetCertificate
