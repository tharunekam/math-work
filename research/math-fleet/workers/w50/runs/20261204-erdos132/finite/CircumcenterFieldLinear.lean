import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic

namespace Erdos132.CircumcenterFieldLinear

/-- Any uniquely determined solution of two linear equations with coefficients
in a real subfield already has both coordinates in the subfield.  The first
row is nonzero whenever it is the bisector equation of distinct sites. -/
theorem unique_solution (K : Subfield ℝ) {a b c d e f x y : ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) (he : e ∈ K) (hf : f ∈ K)
    (row_ne : a ≠ 0 ∨ b ≠ 0) (first : a*x + b*y = e) (second : c*x + d*y = f)
    (unique : ∀ u v : ℝ, a*u + b*v = e → c*u + d*v = f → u=x ∧ v=y) :
    x ∈ K ∧ y ∈ K := by
  have nonsingular : a*d-b*c ≠ 0 := by
    intro singular
    obtain ⟨eqx,eqy⟩ := unique (x+b) (y-a) (by linear_combination first)
      (by linear_combination second - singular)
    rcases row_ne with A | B
    · exact A (by linarith only [eqy])
    · exact B (by linarith only [eqx])
  have fx : x = (e*d-b*f)/(a*d-b*c) := (eq_div_iff nonsingular).mpr (by
    linear_combination d*first-b*second)
  have fy : y = (a*f-e*c)/(a*d-b*c) := (eq_div_iff nonsingular).mpr (by
    linear_combination a*second-c*first)
  rw [fx,fy]
  have det := K.sub_mem (K.mul_mem ha hd) (K.mul_mem hb hc)
  exact ⟨K.div_mem (K.sub_mem (K.mul_mem he hd) (K.mul_mem hb hf)) det,
    K.div_mem (K.sub_mem (K.mul_mem ha hf) (K.mul_mem he hc)) det⟩

end Erdos132.CircumcenterFieldLinear
#print axioms Erdos132.CircumcenterFieldLinear.unique_solution
