import FormalConjectures.Other.Rule30
import UniformTriangle

/-! Uniform moving-triangle defect and white-count estimates specialized to the registered singleton orbit. -/

namespace Rule30

theorem triangle_defects_diverge (m : Nat) :
    ∃ C : Nat, ∀ N, m*N≤2*Rule30TriangleSum.defects state N+C := by
  apply Rule30TriangleBand.many_defects state (fun _ _=>rfl) _ m
  intro j hj
  change decide (j=0)=false
  simp [ne_of_lt hj]

theorem triangle_white_excess (K : Nat) :
    ∃ A : Nat, ∀ N, A≤N → 2*N^2+K*N≤5*Rule30TriangleSum.mass state N := by
  apply Rule30TriangleBand.white_excess state (fun _ _=>rfl) _ K
  intro j hj
  change decide (j=0)=false
  simp [ne_of_lt hj]

theorem triangle_white_excess_at_explicit_threshold (K N : Nat)
    (large : Rule30TriangleUniform.threshold K≤N) :
    2*N^2+K*N≤5*Rule30TriangleSum.mass state N := by
  apply Rule30TriangleUniform.triangle_uniform K N large state (fun _ _=>rfl)
  intro j hj
  change decide (j=0)=false
  simp [ne_of_lt hj]

end Rule30
#print axioms Rule30.triangle_defects_diverge
#print axioms Rule30.triangle_white_excess
#print axioms Rule30.triangle_white_excess_at_explicit_threshold
