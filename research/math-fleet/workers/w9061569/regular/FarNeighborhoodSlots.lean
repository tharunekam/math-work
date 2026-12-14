import Mathlib

namespace Erdos552

theorem far_slot_shifted_plane (x k : ℤ) :
    (2*k+1)*x-k*(k+1) ≤ x^2 := by
  have h : 0 ≤ (x-k)*(x-k-1) := by
    by_cases h : x ≤ k
    · have h1 : x-k ≤ 0 := by omega
      have h2 : x-k-1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have h1 : 0 ≤ x-k := by omega
      have h2 : 0 ≤ x-k-1 := by omega
      exact mul_nonneg h1 h2
  nlinarith only [h]

theorem far_slot_plane_equality (x k : ℤ) :
    (x-k)*(x-k-1) = 0 ↔ x = k ∨ x = k+1 := by
  rw [mul_eq_zero]
  omega

private theorem plane_sum {ι : Type*} (S : Finset ι)
    (c : ι → ℤ) (k : ℤ) :
    (2*k+1)*(∑ i ∈ S, c i)-k*(k+1)*(S.card : ℤ) ≤
      ∑ i ∈ S, (c i)^2 := by
  classical
  have h := Finset.sum_le_sum (fun i (_ : i ∈ S) => far_slot_shifted_plane (c i) k)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  nlinarith only [h]

theorem far_slot_two_planes {ι : Type*} (F O : Finset ι)
    (x : ι → ℤ) (k : ℤ) :
    (2*k+1)*((∑ i ∈ F, x i)+(∑ i ∈ O, x i)) -
      k*(k+1)*((F.card : ℤ)+(O.card : ℤ)) +
      2*(∑ i ∈ F, x i)-2*(k+1)*(F.card : ℤ) ≤
      (∑ i ∈ F, (x i)^2)+(∑ i ∈ O, (x i)^2) := by
  have h₁ := plane_sum F x (k+1)
  have h₂ := plane_sum O x k
  nlinarith only [h₁,h₂]

theorem far_slot_local_ledger (f d s U Q k m z T C r : ℤ)
    (h₁ : Q = f^2+(d-1)*f+s-U)
    (h₂ : (2*k+1)*(d*f+s)-k*(k+1)*m+2*z-2*(k+1)*f ≤ Q)
    (h₃ : T+2*C = U+2*z+2*f*r-2*s) :
    T+2*C ≤ f^2+(2*k+1-2*k*d+2*r)*f-2*(k+1)*s+k*(k+1)*m := by
  nlinarith only [h₁,h₂,h₃]

theorem far_slot_zero_plane (f d s U Q m z T C r : ℤ)
    (h₁ : Q = f^2+(d-1)*f+s-U)
    (h₂ : d*f+s+2*z-2*f ≤ Q)
    (h₃ : T+2*C = U+2*z+2*f*r-2*s) :
    T+2*C+2*s ≤ f*(f+1+2*r) := by
  nlinarith only [h₁,h₂,h₃]

end Erdos552

#print axioms Erdos552.far_slot_shifted_plane
#print axioms Erdos552.far_slot_plane_equality
#print axioms Erdos552.far_slot_two_planes
#print axioms Erdos552.far_slot_local_ledger
#print axioms Erdos552.far_slot_zero_plane
