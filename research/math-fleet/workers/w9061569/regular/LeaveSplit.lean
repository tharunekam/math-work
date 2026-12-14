import Mathlib

namespace Erdos552

theorem leave_split_integer_gap (x k : ℤ) :
    0 ≤ (x-k)*(x-k-1) := by
  by_cases h : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem leave_split_sum_plane {ι : Type*} (P : Finset ι)
    (c : ι → ℤ) (k : ℤ) :
    (2*k+1)*(∑ i ∈ P, c i)-k*(k+1)*(P.card : ℤ) ≤
      ∑ i ∈ P, (c i)^2 := by
  classical
  have h := Finset.sum_le_sum (fun i (_ : i ∈ P) =>
    show (2*k+1)*c i-k*(k+1) ≤ (c i)^2 by
      nlinarith only [leave_split_integer_gap (c i) k])
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  nlinarith only [h]

theorem leave_split_exact_plane {ι : Type*} (P Q : Finset ι)
    (c : ι → ℤ) (k h b t e H Z T d s : ℤ)
    (hp : (∑ i ∈ P, c i) = b*t-e)
    (hq : (∑ i ∈ Q, c i) = H-b*t+e)
    (hz : (∑ i ∈ P, (c i)^2)+(∑ i ∈ Q, (c i)^2) = Z)
    (hZ : Z = t^2+(d-1)*t+s-T) :
    T+(2*k+1)*(b*t-e)-k*(k+1)*(P.card : ℤ)
      +(2*h+1)*(H-b*t+e)-h*(h+1)*(Q.card : ℤ)
      ≤ t^2+(d-1)*t+s := by
  have h1 := leave_split_sum_plane P c k
  have h2 := leave_split_sum_plane Q c h
  rw [hp] at h1
  rw [hq] at h2
  nlinarith only [h1,h2,hz,hZ]

theorem leave_split_normalized_plane (z t e T : ℝ) (k h : ℝ)
    (hb : T+(2*k+1)*(z*t-e)-k*(k+1)*z
          +(2*h+1)*((1-z)*t+e)-h*(h+1)*(1-z) ≤ t^2+t) :
    T+2*(h-k)*e ≤ t^2-2*(k*z+h*(1-z))*t+
      k*(k+1)*z+h*(h+1)*(1-z) := by
  nlinarith only [hb]

theorem leave_split_covariance_identity (z t e : ℝ) :
    (1-z)*(z*t-e)^2+z*((1-z)*t+e)^2 =
      z*(1-z)*t^2+e^2 := by ring

theorem leave_split_covariance_cap (z t e T : ℝ)
    (hb : (1-z)*(z*t-e)^2+z*((1-z)*t+e)^2 ≤
      z*(1-z)*(t^2+t-T)) :
    e^2+z*(1-z)*T ≤ z*(1-z)*t := by
  rw [leave_split_covariance_identity] at hb
  nlinarith only [hb]

theorem leave_split_triangle_free_identity (b t E H q : ℤ)
    (h1 : q = H-b*t+E) (h2 : H=b*t) : E=q := by omega

theorem leave_split_strict_control :
    (59/100 : ℝ) + (4/5)^2 ≤ 5/4 ∧
    (1/100 : ℝ) ≤ (7/10)^2 ∧
    (29/100 : ℝ)^2+(4/5)*(1-4/5)*(1/100) ≤ (4/5)*(1-4/5)*(7/10) ∧
    (1/100 : ℝ)+4*(29/100) > (7/10)^2+(1-4/5)*(6-4*(7/10)) := by
  norm_num

end Erdos552

#print axioms Erdos552.leave_split_integer_gap
#print axioms Erdos552.leave_split_sum_plane
#print axioms Erdos552.leave_split_exact_plane
#print axioms Erdos552.leave_split_normalized_plane
#print axioms Erdos552.leave_split_covariance_identity
#print axioms Erdos552.leave_split_covariance_cap
#print axioms Erdos552.leave_split_triangle_free_identity
#print axioms Erdos552.leave_split_strict_control
