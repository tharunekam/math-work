import Mathlib

open scoped BigOperators

namespace W57.OriginalStraddle

/-- The scalar dot-product bound for translating an isolated unit pair. -/
theorem pair_translation (D c : ℝ) (hD : 3 ≤ D)
    (hc : 2*D^2-(D+1)^2 ≤ 2*c) : 0 < c := by
  have hh : 0 ≤ (D-3)*(D+1) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [hh,hc]

/-- A simultaneous neutral diameter edge strictly shortens at second order
even when both of its endpoints rotate about fixed unit anchors. The
geometric acceleration identity and speed triangle inequality are inputs. -/
theorem neutral_second_order (D a b s : ℝ) (hD : 2 < D)
    (hs : s ≤ (a+b)^2) (hpos : 0 < a^2+b^2) :
    s-D*(a^2+b^2) < 0 := by
  have hsq := sq_nonneg (a-b)
  have hp : 0 < (D-2)*(a^2+b^2) := mul_pos (by linarith) hpos
  nlinarith only [hs,hsq,hp]

/-- Finite sum of the per-arc incident-edge bounds, with overlap allowed. -/
theorem incident_budget {ι : Type*} (I : Finset ι) (cnt len : ι → ℝ)
    (D dmax : ℝ)
    (hlocal : ∀ i ∈ I, cnt i ≤ D*len i+(1+2*dmax)) :
    (∑ i ∈ I, cnt i) ≤ D*(∑ i ∈ I, len i)+(I.card : ℝ)*(1+2*dmax) := by
  calc
    (∑ i ∈ I, cnt i) ≤ ∑ i ∈ I, (D*len i+(1+2*dmax)) :=
      Finset.sum_le_sum hlocal
    _ = D*(∑ i ∈ I, len i)+(I.card : ℝ)*(1+2*dmax) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp [nsmul_eq_mul] <;> ring

/-- Original protected-protected edge lower bound, conditional on the
pruned chord count and the proved incident-direction budget. -/
theorem protected_budget (D t h e j alpha dmax : ℝ)
    (ht : D ≤ t) (hpartition : t ≤ h+e)
    (he : e ≤ D*alpha+j*(1+2*dmax)) :
    D-D*alpha-j*(1+2*dmax) ≤ h := by
  linarith only [ht,hpartition,he]

#print axioms pair_translation
#print axioms neutral_second_order
#print axioms incident_budget
#print axioms protected_budget

end W57.OriginalStraddle
