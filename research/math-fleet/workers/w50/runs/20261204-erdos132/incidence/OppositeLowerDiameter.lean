import Mathlib

namespace W50.OppositeLowerDiameter

theorem planar_gram_identity (a b c d e f : ℝ) :
    (a^2+b^2)*(c^2+d^2)*(e^2+f^2) +
      2*(a*c+b*d)*(a*e+b*f)*(c*e+d*f) -
      (a^2+b^2)*(c*e+d*f)^2 -
      (c^2+d^2)*(a*e+b*f)^2 -
      (e^2+f^2)*(a*c+b*d)^2 = 0 := by
  ring

theorem unit_gram (a b c d e f : ℝ)
    (ha : a^2+b^2=1) (hc : c^2+d^2=1) (he : e^2+f^2=1) :
    1 + 2*(a*c+b*d)*(a*e+b*f)*(c*e+d*f) -
      (c*e+d*f)^2 - (a*e+b*f)^2 - (a*c+b*d)^2 = 0 := by
  have h := planar_gram_identity a b c d e f
  rw [ha, hc, he] at h
  linarith

theorem trapezoid_diagonal (x y h M D : ℝ)
    (hm : 4*M = 4*h^2+(x-y)^2)
    (hd : 4*D = 4*h^2+(x+y)^2) :
    D = M+x*y := by
  nlinarith

theorem trapezoid_dot (x y h M D : ℝ)
    (hm : 4*M = 4*h^2+(x-y)^2)
    (hd : 4*D = 4*h^2+(x+y)^2) :
    2*(h^2-(x+y)^2/4) = 2*M-x^2-y^2 := by
  nlinarith

theorem opposite_side_perpendicular (u v w z : ℝ)
    (h : (w+u)^2+(z+v)^2 = (w-u)^2+(z-v)^2) :
    w*u+z*v=0 := by
  nlinarith

theorem double_base_difference (x y t h z : ℝ) :
    ((t+x)^2+z^2-((t-x)^2+z^2)) -
      2*((t+y/2)^2+(z-h)^2-((t-y/2)^2+(z-h)^2)) =
      4*t*(x-y) := by
  ring

-- The sorted three negative valuation magnitudes are positive even integers.
-- This is the exact unique-minimum arithmetic; physical valuation and
-- ultrametric transport are distinct prerequisites.
theorem gram_valuation_unique_min (m n p a b c : ℤ)
    (hm : m = 2*a) (hn : n = 2*b) (hp : p = 2*c)
    (horder : p ≤ n ∧ n ≤ m) (hpos : 2 ≤ p) :
    1-m-n-p < -2*m ∨
      (-2*m < 1-m-n-p ∧ n < m ∧ p < m) := by
  omega

theorem unequal_parity_no_double (a b : ℤ) : 2*a ≠ 1+2*b := by
  omega

theorem square_gap (k : ℝ) (hk : 2 ≤ k) :
    (k-1)^2 < k^2-1 ∧ k^2-1 < k^2 := by
  constructor <;> nlinarith

theorem orthogonal_opposite_norm (a b : ZMod 3) :
    (a-b)^2+(b+a)^2 = -(a^2+b^2) := by
  have h : (2 : ZMod 3) = -1 := by decide
  calc
    _ = 2*(a^2+b^2) := by ring
    _ = _ := by rw [h]; ring

theorem residual_count (r d N : ℕ) (hr : r ≤ 9) (hd : d ≤ 2)
    (hN : N = r+d) (hlarge : 11 ≤ N) :
    r = 9 ∧ d = 2 ∧ N = 11 := by
  omega

end W50.OppositeLowerDiameter

#print axioms W50.OppositeLowerDiameter.planar_gram_identity
#print axioms W50.OppositeLowerDiameter.unit_gram
#print axioms W50.OppositeLowerDiameter.trapezoid_diagonal
#print axioms W50.OppositeLowerDiameter.trapezoid_dot
#print axioms W50.OppositeLowerDiameter.opposite_side_perpendicular
#print axioms W50.OppositeLowerDiameter.double_base_difference
#print axioms W50.OppositeLowerDiameter.gram_valuation_unique_min
#print axioms W50.OppositeLowerDiameter.unequal_parity_no_double
#print axioms W50.OppositeLowerDiameter.square_gap
#print axioms W50.OppositeLowerDiameter.orthogonal_opposite_norm
#print axioms W50.OppositeLowerDiameter.residual_count
