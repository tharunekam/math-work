import Mathlib

namespace Fleet661

theorem diagonalContext_min_sum (m k l : ℤ) :
    min k l + min (m-k) (m-l) = m - |k-l| := by
  rcases le_total k l with h | h
  · rw [min_eq_left h, min_eq_right (by omega : m-l ≤ m-k),
        abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, min_eq_left (by omega : m-k ≤ m-l),
        abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem shiftedDifference_skim (x y t X Y : ℝ)
    (hx : x < X) (hy : y < Y) :
    |x-y-t| < |X-y-t| ∨ |x-y-t| < |x-Y-t| := by
  by_cases h : 0 ≤ x-y-t
  · left
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ X-y-t)]
    linarith
  · right
    rw [abs_of_nonpos (by linarith : x-y-t ≤ 0),
        abs_of_nonpos (by linarith : x-Y-t ≤ 0)]
    linarith

theorem diagonalContext_circle_real_fiber (x y y' r : ℝ)
    (h : x^2+y^2=r) (h' : x^2+y'^2=r) :
    y=y' ∨ y= -y' := by
  have hm : (y-y')*(y+y')=0 := by nlinarith
  rcases mul_eq_zero.mp hm with hm | hm
  · left
    linarith
  · right
    linarith

theorem diagonalContext_norm_scale (Q R : ℝ) (m : ℕ)
    (hQ : 0 < Q) (hR : 0 ≤ R) :
    Real.sqrt (Q^m*R) = Real.sqrt (Q^m)*Real.sqrt R := by
  exact Real.sqrt_mul (by positivity) R

end Fleet661
