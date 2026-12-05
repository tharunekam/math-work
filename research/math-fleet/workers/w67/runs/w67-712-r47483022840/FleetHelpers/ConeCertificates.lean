import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace FleetHelpers.ConeCertificates
open scoped BigOperators
variable {V J : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype J]

def generated (r : J → V) (x : V) : Prop :=
  ∃ a : J → ℝ, (∀ j, 0 ≤ a j) ∧ x = ∑ j, a j • r j

theorem linear (f : V →ₗ[ℝ] ℝ) (r : J → V) (x : V)
    (hx : generated r x) (h : ∀ i, 0 ≤ f (r i)) : 0 ≤ f x := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha i) (h i))

theorem quadratic (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (r : J → V) (x : V)
    (hx : generated r x) (h : ∀ i j, 0 ≤ f (r i) (r j)) : 0 ≤ f x x := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha i)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j) (h i j))))

theorem cubic (f : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (r : J → V) (x : V)
    (hx : generated r x) (h : ∀ i j k, 0 ≤ f (r i) (r j) (r k)) : 0 ≤ f x x x := by
  obtain ⟨a,ha,rfl⟩ := hx
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha i)
    (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j)
      (Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (h i j k))))))

/-- A signed linear combination of equal stationary slices may be used
provided the sum of its multipliers is strictly positive. -/
theorem stationary_mixture {K : Type*} [Fintype K] (l : K → ℝ) (D target : ℝ)
    (s : K → ℝ) (same : ∀ i, s i = D) (total : 0 < ∑ i, l i)
    (sign : 0 ≤ ∑ i, l i*(target-s i)) : D ≤ target := by
  simp only [same,← Finset.sum_mul] at sign
  by_contra! above
  exact (not_lt_of_ge sign) (mul_neg_of_pos_of_neg total (sub_neg.mpr above))

end FleetHelpers.ConeCertificates
