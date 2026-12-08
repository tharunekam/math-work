import Mathlib

namespace W16SmallAnchor

/-- A nonnegative cost on the full sample space bounds a constant deficit on a subfamily. -/
theorem subfamily_deficit {ι : Type*} (all good : Finset ι)
    (hsub : good ⊆ all) (V : ι → ℝ) (D c : ℝ)
    (hV : ∀ i, 0 ≤ V i) (hc : 0 ≤ c)
    (h : ∀ i ∈ good, D ^ 2 ≤ c * V i) :
    (good.card : ℝ) * D ^ 2 ≤ c * ∑ i ∈ all, V i := by
  calc
    (good.card : ℝ) * D ^ 2 = ∑ _i ∈ good, D ^ 2 := by simp
    _ ≤ ∑ i ∈ good, c * V i := Finset.sum_le_sum h
    _ = c * ∑ i ∈ good, V i := by rw [Finset.mul_sum]
    _ ≤ c * ∑ i ∈ all, V i := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hV i)

/-- The double-counting coverage inequality transfers the subfamily bound to all samples. -/
theorem covering_transfer (M B C D c V : ℝ)
    (hC : 0 ≤ C) (hcover : M ≤ C * B)
    (h : B * D ^ 2 ≤ c * V) :
    M * D ^ 2 ≤ C * c * V := by
  calc
    M * D ^ 2 ≤ (C * B) * D ^ 2 := mul_le_mul_of_nonneg_right hcover (sq_nonneg D)
    _ = C * (B * D ^ 2) := by ring
    _ ≤ C * (c * V) := mul_le_mul_of_nonneg_left h hC
    _ = C * c * V := by ring

#print axioms subfamily_deficit
#print axioms covering_transfer

end W16SmallAnchor
