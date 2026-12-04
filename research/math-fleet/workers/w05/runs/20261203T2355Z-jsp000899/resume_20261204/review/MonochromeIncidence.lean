import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-! Signed incidence counting used to bound monochromatic triangle codegrees.
The geometric clique and general-position hypotheses are separate. -/

namespace MonochromeIncidence
open scoped BigOperators

/-- A positive excess may be charged at least once; a negative excess may
be charged at most once. The resulting upper bound can be summed by blocks.
In the geometric application the edge excess is its triangle codegree minus
six, the blocks are maximal monochromatic five-cliques, and c is incidence. -/
theorem signedIncidenceBound {E H : Type*} (edges : Finset E) (blocks : Finset H)
    (w : E → ℤ) (c : H → E → ℤ) (cap : H → ℤ)
    (high : ∀ e ∈ edges, 0 < w e → 1 ≤ ∑ h ∈ blocks, c h e)
    (low : ∀ e ∈ edges, w e ≤ 0 → (∑ h ∈ blocks, c h e) ≤ 1)
    (blockCap : ∀ h ∈ blocks, (∑ e ∈ edges, c h e * w e) ≤ cap h) :
    (∑ e ∈ edges, w e) ≤ ∑ h ∈ blocks, cap h := by
  calc
    (∑ e ∈ edges, w e) ≤ ∑ e ∈ edges, (∑ h ∈ blocks, c h e) * w e := by
      apply Finset.sum_le_sum
      intro e he
      rcases lt_or_ge 0 (w e) with hp | hn
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (high e he hp) hp.le
      · simpa only [one_mul] using mul_le_mul_of_nonpos_right (low e he hn) hn
    _ = ∑ h ∈ blocks, ∑ e ∈ edges, c h e * w e := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ h ∈ blocks, cap h := Finset.sum_le_sum blockCap

#print axioms signedIncidenceBound
end MonochromeIncidence
