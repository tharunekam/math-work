import Mathlib

namespace Erdos77WeightedAnchor

/-- The weighted support-defect transfer from the exact pin incidence sums. -/
theorem weighted_support_deficit {ι : Type*} (W : Finset ι)
    (k p L C : ℤ) (r b : ι → ℤ)
    (hR : L ≤ ∑ w ∈ W, r w)
    (hB : (∑ w ∈ W, b w) ≤ C) :
    L - C - (k-p)*(W.card : ℤ) ≤
      ∑ w ∈ W, max 0 (p-(k-r w+b w)) := by
  have hid : (∑ w ∈ W, (p-(k-r w+b w))) =
      (p-k)*(W.card : ℤ) + (∑ w ∈ W, r w) - (∑ w ∈ W, b w) := by
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, nsmul_eq_mul] <;> ring
  have hmul : (p-k)*(W.card : ℤ) = -((k-p)*(W.card : ℤ)) := by ring
  calc
    _ ≤ ∑ w ∈ W, (p-(k-r w+b w)) := by rw [hid, hmul]; omega
    _ ≤ _ := Finset.sum_le_sum fun w _ => le_max_right 0 _

#print axioms weighted_support_deficit

end Erdos77WeightedAnchor
