import Mathlib

namespace Fleet661

theorem valuation_triple_cubic_identity (m u : ℤ) :
    u*(u-1)*(u-2)+(m-u)*(m-u-1)*(m-u-2) =
      m*(m-1)*(m-2)-3*(m-2)*u*(m-u) := by ring

theorem valuation_triple_balance_even (k u : ℤ) (hk : 1 ≤ k) :
    k*(k-1)*(k-2)+k*(k-1)*(k-2) ≤
      u*(u-1)*(u-2)+(2*k-u)*(2*k-u-1)*(2*k-u-2) := by
  have h : 0 ≤ 3*(2*k-2)*(u-k)^2 :=
    mul_nonneg (by omega) (sq_nonneg _)
  nlinarith only [h]

theorem valuation_triple_balance_odd (k u : ℤ) (hk : 1 ≤ k) :
    k*(k-1)*(k-2)+(k+1)*k*(k-1) ≤
      u*(u-1)*(u-2)+(2*k+1-u)*(2*k-u)*(2*k-1-u) := by
  have h : 0 ≤ (u-k)*(u-k-1) := by
    by_cases hu : u ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hh := mul_nonneg (show 0 ≤ 3*(2*k-1) by omega) h
  nlinarith only [hh]

theorem valuation_gaussian_det_scaling (a b x y u v : ℤ) :
    (a*x-b*y)*(b*u+a*v)-(b*x+a*y)*(a*u-b*v) =
      (a^2+b^2)*(x*v-y*u) := by ring

theorem valuation_gaussian_det_dvd (a b x y u v : ℤ) :
    a^2+b^2 ∣ (a*x-b*y)*(b*u+a*v)-(b*x+a*y)*(a*u-b*v) := by
  exact ⟨x*v-y*u, valuation_gaussian_det_scaling a b x y u v⟩

theorem valuation_five_triple_budget (N H d : ℕ)
    (h : (16*N)^10*d^2 ≤ H^30) : (16*N)^10*d^2 ≤ (H^3)^10 := by
  calc
    _ ≤ H^30 := h
    _ = _ := by rw [← pow_mul]

end Fleet661
