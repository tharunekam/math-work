import Mathlib

namespace Erdos552

open scoped BigOperators

theorem edge_quartic_exact (a d x : ℝ) :
    (d-x^2)^2 + 2*(a-1)*x*(d-x^2)
      - (a*(a-1)-(2*a-1))*(d-x^2) + a*(a-1)*x =
    (x^2+x-d)*(x^2-(2*a-1)*x+a*(a-1)-d)+(2*a-1)*d := by
  ring

/-- Retain the two diagonal summands of a nonnegative square. -/
theorem edge_quartic_two_entries
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ : ∀ i j, 0 ≤ Q i j) (i j : ι) (hij : i ≠ j) :
    (Q i i + Q j j) * Q i j ≤ (Q * Q) i j := by
  rw [Matrix.mul_apply]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (s := ({i,j} : Finset ι)) (t := Finset.univ)
    (f := fun l => Q i l * Q l j)
    (Finset.subset_univ _) (fun l _ _ => mul_nonneg (hQ i l) (hQ l j))
  simp [hij] at h
  linarith only [h]

/-- If the diagonal is 1-u, retain both low-degree endpoint terms. -/
theorem edge_quartic_retained_entry (aij qij q2ij ui uj : ℝ)
    (ha : 0 ≤ aij) (hq : qij ≤ 1) (hi : 0 ≤ ui) (hj : 0 ≤ uj)
    (h : (2-ui-uj)*qij ≤ q2ij) :
    2*aij*qij-aij*(ui+uj) ≤ aij*q2ij := by
  have h1 := mul_nonneg (add_nonneg hi hj) (sub_nonneg.mpr hq)
  have h2 : 2*qij-(ui+uj) ≤ q2ij := by nlinarith only [h, h1]
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  linarith only [h3]

/-- The normalized lower trace minus its principal contribution. -/
theorem edge_quartic_gap (a : ℝ) (ha : a ≠ 1) :
    2*(a-1)+a*(a-1)+(2-(a*(a-1)-(2*a-1)))*(1-1/(4*(a-1)))
        - (3*a-3/4) = a*(5*a-8)/(4*(a-1)) := by
  have hh : a-1 ≠ 0 := sub_ne_zero.mpr ha
  field_simp [hh]
  <;> ring

theorem edge_quartic_gap_positive (a : ℝ) (ha : 2 ≤ a) :
    0 < a*(5*a-8)/(4*(a-1)) := by
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem edge_quartic_two_gaps :
    (2 : ℚ)*(5*2-8)/(4*(2-1))=1 ∧
    (3 : ℚ)*(5*3-8)/(4*(3-1))=21/8 := by norm_num

end Erdos552

#print axioms Erdos552.edge_quartic_exact
#print axioms Erdos552.edge_quartic_two_entries
#print axioms Erdos552.edge_quartic_retained_entry
#print axioms Erdos552.edge_quartic_gap
#print axioms Erdos552.edge_quartic_gap_positive
#print axioms Erdos552.edge_quartic_two_gaps
