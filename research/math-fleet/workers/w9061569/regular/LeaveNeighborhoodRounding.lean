import Mathlib

namespace Erdos552

theorem leave_slot_integer_gap (x k : ℤ) :
    0 ≤ (x-k)*(x-k-1) := by
  by_cases h : x ≤ k
  · have h1 : x-k ≤ 0 := by omega
    have h2 : x-k-1 ≤ 0 := by omega
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  · have h1 : 0 ≤ x-k := by omega
    have h2 : 0 ≤ x-k-1 := by omega
    exact mul_nonneg h1 h2

theorem leave_slot_integer_plane (x k : ℤ) :
    (2*k+1)*x-k*(k+1) ≤ x^2 := by
  nlinarith only [leave_slot_integer_gap x k]

theorem leave_slot_sum_bound {ι : Type*} (S : Finset ι)
    (c : ι → ℤ) (k : ℤ) :
    (2*k+1)*(∑ i ∈ S, c i)-k*(k+1)*(S.card : ℤ) ≤
      ∑ i ∈ S, (c i)^2 := by
  classical
  have h := Finset.sum_le_sum (fun i (_ : i ∈ S) => leave_slot_integer_plane (c i) k)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [mul_comm (S.card : ℤ) (k*(k+1))] at h
  exact h

theorem leave_slot_local (ell d s b m T z k : ℤ)
    (h1 : z = ell^2+(d-1)*ell+s-T-b^2)
    (h2 : (2*k+1)*(d*ell+s-b)-k*(k+1)*m ≤ z) :
    T+b*(b-2*k-1) ≤ ell^2-(2*k*d+1)*ell-2*k*s+k*(k+1)*m := by
  nlinarith only [h1,h2]

theorem leave_slot_improvement (b k g : ℤ) :
    k*(k+1)*(g+1)+b*(b-2*k-1) ≥ k*(k+1)*g := by
  nlinarith only [leave_slot_integer_gap b k]

theorem leave_slot_triangle_free_regular (ell d n T : ℤ)
    (hn : n = ell+1+d*(d-1))
    (h : T+d*(d-3) ≤ ell^2-(2*d+1)*ell+2*(n-1-d)) :
    T ≤ (ell-d)*(ell-d+1) := by
  nlinarith only [hn,h]

theorem leave_slot_near_band_cap (p : ℝ) :
    (1-p)*((3/2-p)^2-2*(3/2-p)+2)+p*(1/2-p)^2 =
    5/4-2*p+p^2 := by
  ring

theorem leave_slot_class_variance (p a b : ℝ) :
    (1-p)*a^2+p*b^2 =
      ((1-p)*a+p*b)^2+p*(1-p)*(a-b)^2 := by
  ring

theorem leave_slot_profile_excluded (T : ℝ)
    (h : T+(2/5 : ℝ)^2 ≤ 5/4) : T < 23/20 := by
  linarith

end Erdos552

#print axioms Erdos552.leave_slot_integer_gap
#print axioms Erdos552.leave_slot_integer_plane
#print axioms Erdos552.leave_slot_sum_bound
#print axioms Erdos552.leave_slot_local
#print axioms Erdos552.leave_slot_improvement
#print axioms Erdos552.leave_slot_triangle_free_regular
#print axioms Erdos552.leave_slot_near_band_cap
#print axioms Erdos552.leave_slot_class_variance
#print axioms Erdos552.leave_slot_profile_excluded
