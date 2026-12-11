import Mathlib

namespace Fleet661

theorem fixedContextRank_residual_product (x y a b : ℤ) :
    (x*a-y*b)^2+(x*b+y*a)^2=(x^2+y^2)*(a^2+b^2) := by
  ring

theorem fixedContextRank_changed_row_dvd (p F G R S : ℕ)
    (hp : Nat.Prime p) (hEq : F*R=G*S) (hG : p∣G) (hF : ¬p∣F) :
    p∣R := by
  have hd : p ∣ G*S := dvd_mul_of_dvd_left hG S
  rw [← hEq] at hd
  exact (hp.dvd_mul.mp hd).resolve_left hF

theorem fixedContextRank_norm_sum_bound (x y a b : ℝ) :
    (x+a)^2+(y+b)^2 ≤ 2*(x^2+y^2)+2*(a^2+b^2) := by
  nlinarith [sq_nonneg (x-a),sq_nonneg (y-b)]

theorem fixedContextRank_two_term_square (x y : ℝ) :
    (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

end Fleet661
