import Mathlib

open scoped BigOperators

namespace Erdos552

theorem local_cube_cutoff (x s e : ℝ) (hx : x ≤ s) :
    x^3 ≤ if e < x then s*x^2 else e*x^2 := by
  by_cases h : e < x
  · rw [if_pos h]
    calc
      x^3 = x*x^2 := by ring
      _ ≤ s*x^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  · rw [if_neg h]
    calc
      x^3 = x*x^2 := by ring
      _ ≤ e*x^2 := mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg _)

theorem local_cube_cutoff_weighted (x w s e : ℝ)
    (hx : x ≤ s) (hw : 0 ≤ w) :
    w*x^3 ≤ w*(if e < x then s*x^2 else e*x^2) :=
  mul_le_mul_of_nonneg_left (local_cube_cutoff x s e hx) hw

theorem local_cube_cutoff_sum {ι : Type*} (S : Finset ι)
    (r w : ι → ℝ) (s e : ℝ)
    (hr : ∀ i ∈ S, r i ≤ s) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i*(r i)^3) ≤
      ∑ i ∈ S, w i*(if e < r i then s*(r i)^2 else e*(r i)^2) := by
  exact Finset.sum_le_sum fun i hi =>
    local_cube_cutoff_weighted (r i) (w i) s e (hr i hi) (hw i hi)

theorem local_cube_energy_debit (E Eh B Bh K b κ κh θ e eh : ℝ)
    (hE : E ≤ K) (hEh : Eh ≤ b)
    (hB : κ-e ≤ B) (hBh : κh-eh ≤ Bh) (hθ : 0 ≤ θ) :
    (E-B)+2*θ*(Eh-Bh) ≤ K-κ+2*θ*(b-κh)+e+2*θ*eh := by
  have h1 : E-B ≤ K-κ+e := by linarith
  have h2 : Eh-Bh ≤ b-κh+eh := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*θ by positivity)
  linarith

theorem triangle_free_class_capacity_algebra (τ p m : ℝ)
    (hm : m ≤ p*(1/2-p))
    (hτ : τ ≤ (1-p)^2+2*m) :
    τ ≤ 1/4+2*(1/2-p)-(1/2-p)^2 := by
  nlinarith

theorem local_cube_saturation (τ κ : ℝ)
    (h : τ^2 ≤ (1/2-κ)/6) :
    κ+6*τ^2 ≤ 1/2 := by
  linarith

end Erdos552

#print axioms Erdos552.local_cube_cutoff
#print axioms Erdos552.local_cube_cutoff_weighted
#print axioms Erdos552.local_cube_cutoff_sum
#print axioms Erdos552.local_cube_energy_debit
#print axioms Erdos552.triangle_free_class_capacity_algebra
#print axioms Erdos552.local_cube_saturation
