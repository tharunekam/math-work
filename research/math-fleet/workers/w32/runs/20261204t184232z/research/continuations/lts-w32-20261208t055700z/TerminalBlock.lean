import Mathlib

namespace Fleet661

theorem orientation_gaussian_product_even (x y z w : ℤ) :
    (x*(2*w)+(2*y)*z) = 2*(x*w+y*z) := by ring

theorem orientation_switch_norm_lower (p x y t : ℤ)
    (hp : 0 < p) (ht : t ≠ 0) (hy : y = 2*p*t) :
    (2*p)^2 ≤ x^2+y^2 := by
  have hs : 1 ≤ t^2 := by
    rcases (show t ≤ -1 ∨ 1 ≤ t by omega) with h | h
    · nlinarith
    · nlinarith
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg (2*p))
  have he : y^2 = (2*p)^2*t^2 := by rw [hy]; ring
  nlinarith [hm, he, sq_nonneg x]

theorem terminal_gaussian_norm_mul (a b c d : ℤ) :
    (a*c-b*d)^2+(a*d+b*c)^2 =
      (a^2+b^2)*(c^2+d^2) := by ring

theorem terminal_coset_norm_lower (a b c d p : ℤ)
    (hp : 0 ≤ p) (hN : p = a^2+b^2)
    (hN' : 1 ≤ c^2+d^2) :
    p ≤ (a*c-b*d)^2+(a*d+b*c)^2 := by
  rw [terminal_gaussian_norm_mul, ← hN]
  simpa using mul_le_mul_of_nonneg_left hN' hp

theorem terminal_height_difference_bound (a b c d R : ℝ)
    (ha : a^2+b^2 ≤ R^2) (hc : c^2+d^2 ≤ R^2) :
    (a-c)^2+(b-d)^2 ≤ 4*R^2 := by
  nlinarith [sq_nonneg (a+c), sq_nonneg (b+d)]

theorem terminal_bad_edge_budget (m n t g C Bad : ℝ)
    (h : Bad*t ≤ C) (hC : C ≤ n*t*g)
    (ht : 0 < t) : Bad ≤ n*g := by
  have h' : (Bad-n*g)*t ≤ 0 := by nlinarith
  have h'' := (mul_nonpos_iff_of_pos_right ht).mp h'
  linarith

theorem terminal_balanced_palette (n h K : ℝ)
    (hdec : 2*K ≥ n-(h-1)) :
    (n-h+1)/2 ≤ K := by linarith

end Fleet661
