import Mathlib

namespace Fleet661

/- Research-only interfaces: the first identity is purely algebraic, independent of
   Gaussian factorization; the latter bounds apply after the divisibility transfer. -/
theorem amplified_norm_difference_identity {R : Type*} [CommRing R]
    (ax ay bx by cx cy : R) :
    (bx - ax)^2 + (by - ay)^2 - ((cx - ax)^2 + (cy - ay)^2) =
    (bx - cx) * (bx + cx - 2 * ax) +
      (by - cy) * (by + cy - 2 * ay) := by
  ring

theorem amplified_conjugate_difference_identity {R : Type*} [CommRing R]
    (a b c aa bb cc : R) :
    (b-a)*(bb-aa) - (c-a)*(cc-aa) =
      (b-c)*(bb-aa) + (c-a)*(bb-cc) := by
  ring

theorem amplified_plotkin_real (M W T : ℝ)
    (hM : 0 ≤ M) (hgap : 0 < 2*T-W)
    (h : 2*(M-1)*T ≤ M*W) :
    M ≤ (2*T)/(2*T-W) := by
  apply (le_div_iff₀ hgap).2
  nlinarith

theorem amplified_rectangle_impossible (X Y U V r P : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hr : 0 < r)
    (hP : r < P) (hU : X ≤ U) (hV : Y ≤ V)
    (h1 : U*P ≤ Y*r) (h2 : V*P ≤ X*r) : False := by
  have hP0 : 0 ≤ P := by linarith
  have h3 : X*P ≤ Y*r := (mul_le_mul_of_nonneg_right hU hP0).trans h1
  have h4 : Y*P ≤ X*r := (mul_le_mul_of_nonneg_right hV hP0).trans h2
  have h5 : X*r < X*P := mul_lt_mul_of_pos_left hP hX
  have h6 : Y*r < Y*P := mul_lt_mul_of_pos_left hP hY
  have h7 : X*r < Y*r := h5.trans_le h3
  have h8 : Y*r < X*r := h6.trans_le h4
  exact (lt_asymm h7) h8

end Fleet661
