module
public import FiveColors

public section
namespace Erdos132.Seven

open Erdos132.FiveColors

private theorem quadratic_shape_table (s : Shape) (x : ℝ) (hx : 1 < x)
    (h2 : x ≠ 2) (h3 : x ≠ 3) :
    factor x s = 0 ↔
      ((s = .quadratic ∨ s = .quadraticB) ∧ x^2-4*x+1 = 0) ∨
      (s = .other ∧ x^2-3*x+1 = 0) := by
  have h0 : x ≠ 0 := by linarith
  have hp : x + 1 ≠ 0 := by linarith
  have ha : 3*x - 1 ≠ 0 := by linarith
  have hb : 2*x - 1 ≠ 0 := by linarith
  have h2s : x-2 ≠ 0 := sub_ne_zero.mpr h2
  have h3s : x-3 ≠ 0 := sub_ne_zero.mpr h3
  cases s <;> simp [factor,mul_eq_zero,h0,h2s,h3s,hp,ha,hb]

/-- At the four-anchor ratio 2+√3 the only zero shapes are the two
whose determinants contain x²−4x+1. -/
theorem square_root_three_shapes (s : Shape) (x : ℝ) (hx : 1 < x)
    (h : x^2-4*x+1 = 0) :
    factor x s = 0 ↔ s = .quadratic ∨ s = .quadraticB := by
  have h2 : x ≠ 2 := by rintro rfl; norm_num at h
  have h3 : x ≠ 3 := by rintro rfl; norm_num at h
  have hg : x^2-3*x+1 ≠ 0 := by linarith
  simp [quadratic_shape_table s x hx h2 h3,h,hg]

/-- At the four-anchor ratio (3+√5)/2 a determinant vanishes exactly
for a shape whose factor contains x²−3x+1. -/
theorem golden_ratio_shapes (s : Shape) (x : ℝ) (hx : 1 < x)
    (h : x^2-3*x+1 = 0) :
    factor x s = 0 ↔ s = .other := by
  have h2 : x ≠ 2 := by rintro rfl; norm_num at h
  have h3 : x ≠ 3 := by rintro rfl; norm_num at h
  have hg : x^2-4*x+1 ≠ 0 := by linarith
  simp [quadratic_shape_table s x hx h2 h3,h,hg]

end Erdos132.Seven
#print axioms Erdos132.Seven.square_root_three_shapes
#print axioms Erdos132.Seven.golden_ratio_shapes
