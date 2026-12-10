import Mathlib

namespace W57.ChargeTransport

/-- Normalized angle deviations of a triangle conserve charge. -/
theorem normalized_sum (a b c p : ℝ) (hp : p ≠ 0) (h : a+b+c=p) :
    (3*a/p-1)+(3*b/p-1)+(3*c/p-1)=0 := by
  field_simp [hp] <;> linarith

/-- An exceptional triangle has normalized angular cost at most four. -/
theorem exceptional_face_cost (a b c : ℝ)
    (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hs : a+b+c=0) : |a|+|b|+|c| ≤ 4 := by
  rcases le_total 0 a with ha' | ha' <;>
    rcases le_total 0 b with hb' | hb' <;>
    rcases le_total 0 c with hc' | hc'
  all_goals
    first | rw [abs_of_nonneg ha'] | rw [abs_of_nonpos ha']
    first | rw [abs_of_nonneg hb'] | rw [abs_of_nonpos hb']
    first | rw [abs_of_nonneg hc'] | rw [abs_of_nonpos hc']
    linarith

/-- A conserved face's pairing with a bounded test function. -/
theorem centered_face_test (a b c x y z m R : ℝ)
    (hs : a+b+c=0) (hx : |x-m| ≤ R) (hy : |y-m| ≤ R)
    (hz : |z-m| ≤ R) :
    |a*x+b*y+c*z| ≤ R*(|a|+|b|+|c|) := by
  have heq : a*x+b*y+c*z = a*(x-m)+b*(y-m)+c*(z-m) := by
    calc
      _ = a*(x-m)+b*(y-m)+c*(z-m)+m*(a+b+c) := by ring
      _ = _ := by rw [hs, mul_zero, add_zero]
  rw [heq]
  calc
    _ ≤ |a*(x-m)+b*(y-m)|+|c*(z-m)| := abs_add_le _ _
    _ ≤ |a*(x-m)|+|b*(y-m)|+|c*(z-m)| :=
      add_le_add_right (abs_add_le _ _) _
    _ = |a| * |x-m| + |b| * |y-m| + |c| * |z-m| := by simp only [abs_mul]
    _ ≤ R*(|a|+|b|+|c|) := by
      have h1 := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
      have h2 := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
      have h3 := mul_le_mul_of_nonneg_left hz (abs_nonneg c)
      nlinarith only [h1,h2,h3]

/-- Cost of subtracting a signed integer correction. -/
theorem correction_cost (a k : ℝ) : |-a+k| ≤ |a|+|k| := by
  calc
    _ ≤ |-a|+|k| := abs_add_le _ _
    _ = _ := by rw [abs_neg]

/-- Subtraction preserves face conservation. -/
theorem corrected_face_sum (a b c k l m : ℝ)
    (h : a+b+c=0) (hk : k+l+m=0) :
    (-a+k)+(-b+l)+(-c+m)=0 := by
  linarith

/-- The scalar cost estimate, conditional on the graph and geometric bounds. -/
theorem transport_cost (E W P : ℝ) (hW : W ≤ 1350*E/Real.pi)
    (hP : P ≤ 3/4*W) :
    P ≤ 2025*E/(2*Real.pi) := by
  have hp := mul_le_mul_of_nonneg_left hW (show (0:ℝ) ≤ 3/4 by norm_num)
  calc
    P ≤ 3/4*(1350*E/Real.pi) := hP.trans hp
    _ = _ := by ring

#print axioms normalized_sum
#print axioms exceptional_face_cost
#print axioms centered_face_test
#print axioms correction_cost
#print axioms corrected_face_sum
#print axioms transport_cost

end W57.ChargeTransport
