import Mathlib

namespace Erdos552

theorem srg_small_multiple (d x y : ℤ) (hd : 0 < d)
    (hsmall : |y| < d) (hy : y = x * d) : y = 0 := by
  by_contra hne
  have hx : x ≠ 0 := by
    intro hz
    apply hne
    simp [hy, hz]
  have hp : 0 < |x| := abs_pos.mpr hx
  have h1 : 1 ≤ |x| := by omega
  have hb := mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
  rw [hy, abs_mul, abs_of_nonneg (le_of_lt hd)] at hsmall
  linarith

theorem srg_large_quadratic (d A B C : ℤ) (hd : 0 < d)
    (hsmall : |B| + |C| < d)
    (h : A * d * d + B * d + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hC : C = 0 := srg_small_multiple d (-(A*d+B)) C hd
    (by linarith [abs_nonneg B]) (by linear_combination h)
  have hfactor : (A*d+B)*d = 0 := by linear_combination h - hC
  have hf : A*d+B = 0 := (mul_eq_zero.mp hfactor).resolve_right (ne_of_gt hd)
  have hB : B = 0 := srg_small_multiple d (-A) B hd
    (by linarith [abs_nonneg C]) (by linear_combination hf)
  have hAd : A*d = 0 := by linear_combination hf - hB
  exact ⟨(mul_eq_zero.mp hAd).resolve_right (ne_of_gt hd), hB, hC⟩

theorem srg_odd_coefficient_obstruction (a c μ m : ℤ)
    (ha : 0 < a) (hm : 1 < m) (hodd : ∃ z : ℤ, a = 2*z+1)
    (hA : 4*μ*m-(m-1)*a*a = 0)
    (hB : -4*μ*m-2*(m-1)*a*(c-μ+m) = 0) : False := by
  have hprod : ((m-1)*a)*(a+2*(c-μ+m)) = 0 := by
    linear_combination -hA - hB
  have hn : (m-1)*a ≠ 0 := mul_ne_zero (by omega) (ne_of_gt ha)
  have hz := (mul_eq_zero.mp hprod).resolve_left hn
  rcases hodd with ⟨z, hz'⟩
  omega

theorem srg_affine_parameter_obstruction (d a c k μ m : ℤ)
    (hd : 0 < d) (ha : 0 < a) (hm : 1 < m)
    (hodd : ∃ z : ℤ, a = 2*z+1)
    (hk : 2*k = a*d+c)
    (hparam : μ*d*(d-1)*m = (m-1)*k*(k-μ+m))
    (hsmall : |-4*μ*m-2*(m-1)*a*(c-μ+m)| +
      |-(m-1)*c*(c-2*μ+2*m)| < d) : False := by
  have hx : 4*μ*m*d*(d-1) = (m-1)*(a*d+c)*(a*d+c-2*μ+2*m) := by
    calc
      _ = 4*((m-1)*k*(k-μ+m)) := by linear_combination 4*hparam
      _ = (m-1)*(2*k)*(2*k-2*μ+2*m) := by ring
      _ = _ := by rw [hk]
  have hp : (4*μ*m-(m-1)*a*a)*d*d +
      (-4*μ*m-2*(m-1)*a*(c-μ+m))*d +
      (-(m-1)*c*(c-2*μ+2*m)) = 0 := by linear_combination hx
  obtain ⟨hA,hB,_⟩ := srg_large_quadratic d _ _ _ hd hsmall hp
  exact srg_odd_coefficient_obstruction a c μ m ha hm hodd hA hB

end Erdos552

#print axioms Erdos552.srg_small_multiple
#print axioms Erdos552.srg_large_quadratic
#print axioms Erdos552.srg_odd_coefficient_obstruction
#print axioms Erdos552.srg_affine_parameter_obstruction
