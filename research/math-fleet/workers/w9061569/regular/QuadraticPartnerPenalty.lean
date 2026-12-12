import Mathlib

namespace Erdos552

theorem quadratic_partner_minus_two_identity (b d : ℝ) :
    -2*(b-d+2)*(b-d) = 2-2*(b-d+1)^2 := by
  ring

theorem quadratic_partner_minus_two_nonpositive (b d : ℤ) (h : b ≠ d-1) :
    2-2*(b-d+1)^2 ≤ 0 := by
  have hc : b-d+1 ≤ -1 ∨ 1 ≤ b-d+1 := by omega
  rcases hc with hl | hr
  · nlinarith [mul_nonneg (show 0 ≤ -(b-d+1)-1 by omega)
      (show 0 ≤ -(b-d+1)+1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ b-d+1-1 by omega)
      (show 0 ≤ b-d+1+1 by omega)]

theorem quadratic_partner_zero_reflection (x d : ℝ) :
    (-2*x*(x^2-d)-(x^2-d)^2) +
      (-2*(-x)*((-x)^2-d)-((-x)^2-d)^2) =
      -2*(x^2-d)^2 := by
  ring

theorem quadratic_partner_one_reflection (x d : ℝ) :
    (-2*x*(x^2-d)-(x^2-d)^2) +
      (-2*(-x-2)*((-x-2)^2-d)-((-x-2)^2-d)^2) =
      2-2*((x+1)^2-d)^2 := by
  ring

theorem quadratic_partner_special_energy (b d : ℝ) :
    2*(b-d+1/2)^2+(4*b+1)/2 =
      2*d-1+2*(b-d+1)^2 := by
  ring

theorem quadratic_partner_penalty (d c : ℝ) :
    4-2*(2*d-1+2*c^2) ≤ -(4*d-6) := by
  nlinarith [sq_nonneg c]

theorem quadratic_partner_finite (D R n d H M C : ℝ)
    (hn : 0 ≤ n) (hd : 0 < d)
    (hD : (297/1000 : ℝ)*n*d ≤ D)
    (hR : R ≤ (69/5000 : ℝ)*n*d)
    (hN : n ≤ n*d/10000) (hM : M ≤ n)
    (hB : D-7*R+(4*d-6)*C ≤ d*(H+M)+M/2) :
    d*(n/5)+(4*d-6)*C ≤ d*(H+M) := by
  nlinarith [mul_nonneg hn hd.le]

theorem quadratic_partner_packing (D R n d M C : ℝ)
    (hd : 0 ≤ d) (hcount : M+4*C ≤ n)
    (hB : D-7*R+(4*d-6)*C ≤ d*M+M/2) :
    (8*d-4)*C ≤ (d+1/2)*n-D+7*R := by
  have h := mul_le_mul_of_nonneg_left hcount (show 0 ≤ d+1/2 by linarith)
  nlinarith

end Erdos552

#print axioms Erdos552.quadratic_partner_minus_two_identity
#print axioms Erdos552.quadratic_partner_minus_two_nonpositive
#print axioms Erdos552.quadratic_partner_zero_reflection
#print axioms Erdos552.quadratic_partner_one_reflection
#print axioms Erdos552.quadratic_partner_special_energy
#print axioms Erdos552.quadratic_partner_penalty
#print axioms Erdos552.quadratic_partner_finite
#print axioms Erdos552.quadratic_partner_packing
