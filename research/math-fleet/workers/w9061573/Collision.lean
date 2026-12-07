import Mathlib

/-! Finite second-moment certificates for the uncovered part of a periodic singleton sieve. -/

namespace Erdos25Collision
open Finset

variable {α : Type*}

theorem empty_quadratic (s : Finset α) (f : α → ℝ) (u v : ℝ)
    [DecidablePred (fun x => f x = 0)] :
    ((s.filter fun x => f x = 0).card : ℝ) * u^2 ≤
      ∑ x ∈ s, (u-v*f x)^2 := by
  classical
  have he : ∑ x ∈ s.filter (fun x => f x = 0), (u-v*f x)^2 =
      ((s.filter (fun x => f x = 0)).card : ℝ) * u^2 := by
    calc
      _ = ∑ _x ∈ s.filter (fun x => f x = 0), u^2 := by
        apply sum_congr rfl
        intro x hx
        simp [(mem_filter.mp hx).2]
      _ = _ := by simp [nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro x _ _
  exact sq_nonneg _

theorem quadratic_moment (s : Finset α) (f : α → ℝ) (u v : ℝ) :
    ∑ x ∈ s, (u-v*f x)^2 =
      (s.card : ℝ)*u^2 - 2*u*v*(∑ x ∈ s, f x) + v^2*(∑ x ∈ s, (f x)^2) := by
  calc
    _ = ∑ x ∈ s, (u^2 - (2*u*v)*f x + v^2*(f x)^2) := by
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

/-- No independence assumption on the events entering the hit count is needed. -/
theorem blank_second_moment (s : Finset α) (f : α → ℝ)
    [DecidablePred (fun x => f x = 0)] (pos : 0 < ∑ x ∈ s, (f x)^2) :
    ((s.filter (fun x => f x = 0)).card : ℝ) * (∑ x ∈ s, (f x)^2) ≤
      (s.card : ℝ)*(∑ x ∈ s, (f x)^2) - (∑ x ∈ s, f x)^2 := by
  let m := ∑ x ∈ s, f x
  let v := ∑ x ∈ s, (f x)^2
  have h := empty_quadratic s f v m
  rw [quadratic_moment] at h
  change ((s.filter (fun x => f x = 0)).card : ℝ)*v^2 ≤
    (s.card : ℝ)*v^2 - 2*v*m*m + m^2*v at h
  apply (mul_le_mul_iff_left₀ pos).mp
  change (((s.filter (fun x => f x = 0)).card : ℝ)*v)*v ≤ ((s.card : ℝ)*v-m^2)*v
  nlinarith only [h]

#print axioms blank_second_moment

end Erdos25Collision
