import Mathlib

namespace Erdos661DualOrdinate

theorem scaled_norm (P Q x u k l : ℤ) :
    ((x-u)*(P*Q))^2 + (k*P^2-l*Q^2)^2 =
      (x-u)^2*(P*Q)^2 + k^2*P^4 + l^2*Q^4 - 2*k*l*(P*Q)^2 := by
  ring

theorem factor_gap (a b : ℤ) :
    (a+b)^2-(b-a)^2=4*a*b := by
  ring

theorem equal_label_difference (q u v x y : ℤ)
    (h : u^2 + q^2*x^2 = v^2 + q^2*y^2) :
    (u-v)*(u+v)=q^2*(y^2-x^2) := by
  nlinarith [h]

theorem dominant_factor_zero (d z t : ℤ) (hd : 0 < d)
    (h : z=d*t) (hz1 : -d < z) (hz2 : z < d) : z=0 := by
  by_cases ht : t=0
  · simp [h, ht]
  · have ht' : t ≤ -1 ∨ 1 ≤ t := by omega
    rcases ht' with ht' | ht'
    · have hh := mul_nonneg (le_of_lt hd) (show 0 ≤ -1-t by omega)
      nlinarith
    · have hh := mul_nonneg (le_of_lt hd) (show 0 ≤ t-1 by omega)
      nlinarith

end Erdos661DualOrdinate
