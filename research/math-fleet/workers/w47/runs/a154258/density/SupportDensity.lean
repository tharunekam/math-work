import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace A154258.Density

/-- Nonnegative multiplicities with a linear first-moment lower bound and
linear second-moment upper bound have linearly many positive entries. -/
theorem support_card_mul_ge {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    {X c C : ℝ} (hX : 0 < X) (hc : 0 ≤ c) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hfirst : c*X ≤ ∑ i ∈ S, w i) (hsecond : ∑ i ∈ S, (w i)^2 ≤ C*X) :
    c^2*X ≤ ((S.filter (fun i => 0 < w i)).card : ℝ)*C := by
  classical
  let A := S.filter (fun i => 0 < w i)
  have hsub : A ⊆ S := Finset.filter_subset _ _
  have hzero (i) (hi : i ∈ S) (hni : i ∉ A) : w i = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (hw i hi)
    exact fun hpos => hni (Finset.mem_filter.mpr ⟨hi,hpos⟩)
  have hsum : ∑ i ∈ A, w i = ∑ i ∈ S, w i := Finset.sum_subset hsub hzero
  have hsq : ∑ i ∈ A, (w i)^2 = ∑ i ∈ S, (w i)^2 := by
    apply Finset.sum_subset hsub
    intro i hi hni
    simp [hzero i hi hni]
  have cs : (∑ i ∈ A, w i)^2 ≤ (A.card : ℝ) * ∑ i ∈ A, (w i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) w
  apply le_of_mul_le_mul_right _ hX
  calc
    (c^2*X)*X = (c*X)^2 := by ring
    _ ≤ (∑ i ∈ A, w i)^2 :=
      pow_le_pow_left₀ (mul_nonneg hc hX.le) (hsum.symm ▸ hfirst) 2
    _ ≤ (A.card : ℝ) * ∑ i ∈ A, (w i)^2 := cs
    _ ≤ (A.card : ℝ) * (C*X) :=
      mul_le_mul_of_nonneg_left (hsq.symm ▸ hsecond) (Nat.cast_nonneg _)
    _ = ((A.card : ℝ)*C)*X := by ring

end A154258.Density

#print axioms A154258.Density.support_card_mul_ge
