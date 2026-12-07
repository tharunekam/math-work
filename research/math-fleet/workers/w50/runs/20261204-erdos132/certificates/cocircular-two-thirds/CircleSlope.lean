import Mathlib

namespace Erdos132.CircleSlope

/-- Two different curvature zeros have product one. -/
theorem distinct_curvature_roots (b C x y : ℝ) (hb : b ≠ 0) (hxy : x ≠ y)
    (hx : -b*x^2+C*x-b=0) (hy : -b*y^2+C*y-b=0) : x*y=1 := by
  have hprod : b*(x-y)*(x*y-1)=0 := by
    linear_combination x * hy - y * hx
  have hne : b*(x-y) ≠ 0 := mul_ne_zero hb (sub_ne_zero.mpr hxy)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)

/-- The interior observer has slope of absolute value strictly below one. -/
theorem inner_derivative_gap (b c : ℝ) (hb : 0 < b) (h1 : b < 1) (hc : c ≤ 1) :
    0 < 1-((1-b^2)/2+b*c)^2-b^2*(1-c^2) := by
  let A := (1-b^2)/2
  have hb2 : b^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+b by linarith)]
  have hA : 0<A := by dsimp [A]; linarith
  have hprod := mul_pos (sub_pos.mpr h1) (show 0 < 3-b by linarith)
  have hfactor : 0<2-A-2*b*c := by
    dsimp [A]
    nlinarith [mul_nonneg (le_of_lt hb) (sub_nonneg.mpr hc)]
  have heq : 1-(A+b*c)^2-b^2*(1-c^2)=A*(2-A-2*b*c) := by dsimp [A]; ring
  change 0 < 1-(A+b*c)^2-b^2*(1-c^2)
  rw [heq]
  exact mul_pos hA hfactor

theorem outer_curvature_nonzero (b c : ℝ) (lo : 1<b) (hi : b<3) :
    -b*c^2+(2-(1-b^2)/2)*c-b ≠ 0 := by
  intro zero
  let C := 2-(1-b^2)/2
  have hd : C^2-4*b^2=(b^2-1)*(b^2-9)/4 := by dsimp [C]; ring
  have pos : 0<b^2-1 := by
    nlinarith [mul_pos (sub_pos.mpr lo) (show 0 < b+1 by linarith)]
  have neg : b^2-9<0 := by
    nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < b+3 by linarith)]
  have square : (2*b*c-C)^2=C^2-4*b^2 := by
    dsimp [C]
    linear_combination (-4*b) * zero
  nlinarith [sq_nonneg (2*b*c-C), mul_neg_of_pos_of_neg pos neg]

theorem inner_order_at_most_35 (t E : ℕ) (h : t/2 ≤ E) (v : 3*E ≤ t+16) : t ≤ 35 := by omega

theorem outer_order_at_most_51 (t E : ℕ) (h : t/2 ≤ E) (v : 6*E ≤ 2*t+48) : t ≤ 51 := by omega

#print axioms distinct_curvature_roots
#print axioms inner_derivative_gap
#print axioms outer_curvature_nonzero
#print axioms inner_order_at_most_35
#print axioms outer_order_at_most_51

end Erdos132.CircleSlope
