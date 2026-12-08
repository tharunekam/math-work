import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

theorem original_weighted_normalization {X : Type*} [Fintype X] (Y k : X → ℝ) (C : Finset X)
    {b : ℝ} (bp : 0 < b) (mass : (∑ x, Y x)=b) :
    (∑ x, Y x/b)=1 ∧
    (∑ x, (Y x/b)*k x)=(∑ x, Y x*k x)/b ∧
    (∑ x, (if x ∈ C then 0 else Y x/b)*k x)=(∑ x, (if x ∈ C then 0 else Y x)*k x)/b := by
  classical
  refine ⟨by rw [←sum_div,mass,div_self bp.ne'],?_,?_⟩
  · rw [sum_div]
    apply sum_congr rfl
    intro x _
    ring
  · rw [sum_div]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ C
    · simp [h]
    · simp only [if_neg h]
      ring

/-- Recover the *absolute original marked mass* of the Freiman graph after
applying the positive finite-window filter. -/
theorem positive_original_freiman_graph_mass {X : Type*} [Fintype X] (Y μ k : X → ℝ)
    (C : Finset X) {θ γ : ℝ} (tn : θ ≤ 1)
    (yp : ∀ x, 0 ≤ Y x) (dom : ∀ x, Y x ≤ μ x)
    (kp : ∀ x, 0 ≤ k x ∧ k x ≤ 1)
    (mass : γ ≤ ∑ x, Y x*k x)
    (loss : (∑ x, (if x ∈ C then 0 else Y x)*k x) ≤ θ*(∑ x, Y x*k x)) :
    (1-θ)*γ ≤ ∑ x ∈ C.filter (fun x => 0 < k x), μ x := by
  classical
  let B := C.filter (fun x => 0 < k x)
  have split : (∑ x ∈ B, Y x*k x)+(∑ x, (if x ∈ C then 0 else Y x)*k x)=∑ x, Y x*k x := by
    calc
      _ = (∑ x, if x ∈ B then Y x*k x else 0)+(∑ x, (if x ∈ C then 0 else Y x)*k x) := by simp
      _ = _ := by
        rw [←sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hC : x ∈ C
        · by_cases h : 0 < k x
          · simp [B,hC,h]
          · have z : k x=0 := le_antisymm (le_of_not_gt h) (kp x).1
            simp [B,hC,z]
        · simp [B,hC]
  have point (x : X) : Y x*k x ≤ μ x := by
    calc
      _ ≤ Y x*1 := mul_le_mul_of_nonneg_left (kp x).2 (yp x)
      _ = Y x := mul_one _
      _ ≤ _ := dom x
  have orig : (∑ x ∈ B, Y x*k x) ≤ ∑ x ∈ B, μ x := sum_le_sum (fun x _ => point x)
  calc
    _ ≤ (1-θ)*(∑ x, Y x*k x) := mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr tn)
    _ ≤ ∑ x ∈ B, Y x*k x := by linarith
    _ ≤ _ := orig

/-- The discarded mass is identical whether zero-kernel vertices are removed
before or after taking the complement of the core. -/
theorem actual_band_outside_support {X : Type*} [Fintype X] (Y k : X → ℝ) (C : Finset X)
    (nonneg : ∀ x, 0 ≤ k x) :
    (∑ x, if x ∈ C.filter (fun z => 0 < k z) then 0 else Y x*k x) =
      ∑ x, (if x ∈ C then 0 else Y x)*k x := by
  classical
  apply sum_congr rfl
  intro x _
  by_cases hc : x ∈ C
  · by_cases hp : 0 < k x
    · simp [hc,hp]
    · have e : k x=0 := le_antisymm (le_of_not_gt hp) (nonneg x)
      simp [hc,e]
  · simp [hc]

end E138Regularity.PhysicalProbeSampling
