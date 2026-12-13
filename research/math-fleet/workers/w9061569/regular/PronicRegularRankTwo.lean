import Mathlib

namespace Erdos552

theorem pronic_regular_rank_two_polynomial (x d a : ℝ) :
    (x^2+x-d)*(x^2-(2*a-1)*x+a*(a-1)-d) =
    x^4 + (2-2*a)*x^3 + (a^2-3*a-2*d+1)*x^2 +
      (a^2+2*a*d-a-2*d)*x - a^2*d+a*d+d^2 := by
  ring

theorem pronic_regular_rank_two_diagonal (d a q : ℝ) :
    (2*d^2-d)+(2-2*a)*q+(a^2-3*a-2*d+1)*d-a^2*d+a*d+d^2 =
    d^2-2*a*d-2*(a-1)*q := by
  ring

theorem pronic_regular_rank_two_division (d a e : ℝ) :
    (d^2+d-d)*(d^2-(2*a-1)*d+a*(a-1)-d) =
    (d^2+d/2+e)*(d^2-(2*a+1/2)*d+a^2-e+1/4) +
      d*(-a^2/2+2*a*e+e-1/8)-a^2*e+e^2-e/4 := by
  ring

theorem pronic_regular_rank_two_cube (x d : ℝ) :
    (d-x^2)^3 =
      (d-x^2-2*x-5)*(x^2+x-d)*(x^2-3*x+2-d) +
      7*d^2-10*d-10*x^3+(-7*d-1)*x^2+(4*d+10)*x := by
  ring

theorem pronic_regular_rank_two_residue (j : ℤ) (hj : 0 ≤ 16*j-1) :
    15 ≤ 16*j-1 := by
  omega

theorem pronic_regular_rank_two_residue_three (j : ℤ) (hj : 0 ≤ 32*j+27) :
    27 ≤ 32*j+27 := by
  omega

theorem pronic_regular_rank_two_residue_three_high (j : ℤ) (hj : 0 ≤ 32*j-1) :
    31 ≤ 32*j-1 := by
  omega

theorem pronic_regular_rank_two_cubes (x y : ℝ)
    (hx : -3/2 ≤ x) (hx' : x ≤ 1)
    (hy : -3/2 ≤ y) (hy' : y ≤ 1)
    (hs : 15/4 ≤ x^2+y^2) :
    x^3+y^3 ≤ -(15/4) := by
  have hx2 : x^2 ≤ 9/4 := by
    nlinarith [mul_nonneg (show 0 ≤ x+3/2 by linarith) (show 0 ≤ 3/2-x by linarith)]
  have hy2 : y^2 ≤ 9/4 := by
    nlinarith [mul_nonneg (show 0 ≤ y+3/2 by linarith) (show 0 ≤ 3/2-y by linarith)]
  have hxn : x ≤ -1 := by
    by_contra! hn
    have h : x^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (show 0 ≤ 1-x by linarith)]
    linarith
  have hyn : y ≤ -1 := by
    by_contra! hn
    have h : y^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ y+1 by linarith) (show 0 ≤ 1-y by linarith)]
    linarith
  have hc1 : x^3 ≤ -x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -1-x by linarith) (sq_nonneg x)]
  have hc2 : y^3 ≤ -y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -1-y by linarith) (sq_nonneg y)]
  linarith

theorem pronic_regular_rank_two_final (x y : ℝ)
    (hx : -3/2 ≤ x) (hx' : x ≤ 1)
    (hy : -3/2 ≤ y) (hy' : y ≤ 1)
    (hs : 15/4 ≤ x^2+y^2)
    (hc : 9/2 ≤ 55/8+x^3+y^3) : False := by
  have hb := pronic_regular_rank_two_cubes x y hx hx' hy hy' hs
  linarith

end Erdos552

#print axioms Erdos552.pronic_regular_rank_two_polynomial
#print axioms Erdos552.pronic_regular_rank_two_diagonal
#print axioms Erdos552.pronic_regular_rank_two_division
#print axioms Erdos552.pronic_regular_rank_two_cube
#print axioms Erdos552.pronic_regular_rank_two_residue
#print axioms Erdos552.pronic_regular_rank_two_residue_three
#print axioms Erdos552.pronic_regular_rank_two_residue_three_high
#print axioms Erdos552.pronic_regular_rank_two_cubes
#print axioms Erdos552.pronic_regular_rank_two_final
