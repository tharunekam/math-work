import Mathlib

namespace FleetHelpers.OccupancyCapacityResidue

/-- Multiply each certified score inequality by its nonnegative score
and sum; this is the algebraic capacity-join missing-mass bound. -/
theorem weighted_sum_bound {ι : Type*} (s : Finset ι)
    (δ w : ι → ℚ) (S : ℚ) (e : ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, δ i * (w i)^e ≤ S^e) :
    (∑ i ∈ s, δ i * (w i)^(e+1)) ≤ S^e * (∑ i ∈ s, w i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i hi) (hw i hi)

/-- The loss of a type is nonnegative when the best ratio dominates it. -/
theorem loss_nonneg (a W A w : ℤ) (h : A*w ≤ a*W) :
    0 ≤ a*W - A*w := by omega

/-- Sum the linear loss across the individual block instances. -/
theorem loss_sum {ι : Type*} (s : Finset ι)
    (a w : ι → ℤ) (W A : ℤ) :
    (∑ i ∈ s, (a i * W - A * w i)) =
      (∑ i ∈ s, a i) * W - A * (∑ i ∈ s, w i) := by
  rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]

/-- Any lower bound on loss supplies an upper bound on scaled score. -/
theorem score_upper (q W A L v : ℤ) (h : L ≤ q*W - A*v) :
    A*v ≤ q*W-L := by omega

/-- Appending copies of the best type preserves the loss exactly. -/
theorem zero_loss_extension (c W A v m : ℤ) :
    (c+m*A)*W - A*(v+m*W) = c*W-A*v := by ring

end FleetHelpers.OccupancyCapacityResidue
