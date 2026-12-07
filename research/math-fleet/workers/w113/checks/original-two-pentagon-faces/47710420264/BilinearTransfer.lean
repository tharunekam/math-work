import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators
open Finset

namespace VegaMixture

variable {V G R : Type*} [Fintype V] [Fintype G] [Fintype R]

/-- A finite mixture of capacity vectors, or of one row of witnesses. -/
noncomputable def mix (p : G → ℝ) (u : G → V → ℝ) : V → ℝ :=
  ∑ a, p a • u a

theorem mix_apply (p : G → ℝ) (u : G → V → ℝ) (i : V) :
    mix p u i = ∑ a, p a * u a i := by
  classical
  simp [mix, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem bilinear_mix (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (p : G → ℝ) (u v : G → V → ℝ) :
    B (mix p u) (mix p v) = ∑ a, ∑ b, (p a * p b) * B (u a) (v b) := by
  classical
  simp only [mix, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    mul_left_comm (p b) (p a) _

/-- One actual row of a common mixture realizes the average ordered-pair bound. -/
theorem exists_mixed_row [Nonempty R]
    (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (p : G → ℝ) (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (c : G → V → ℝ) (x : R → G → V → ℝ) (m K : ℝ)
    (hcap : ∀ r a i, 0 ≤ x r a i ∧ x r a i ≤ c a i)
    (hmass : ∀ r a, ∑ i, x r a i = m)
    (hpair : ∀ a b, (∑ r, B (x r a) (x r b)) ≤ K) :
    ∃ r : R, (∀ i, 0 ≤ mix p (x r) i ∧ mix p (x r) i ≤ mix p c i) ∧
      (∑ i, mix p (x r) i) = m ∧
      B (mix p (x r)) (mix p (x r)) ≤ K / (Fintype.card R : ℝ) := by
  classical
  have bound : (∑ r, B (mix p (x r)) (mix p (x r))) ≤ K := by
    calc
      _ = ∑ r, ∑ a, ∑ b, (p a * p b) * B (x r a) (x r b) := by
        simp only [bilinear_mix]
      _ = ∑ a, ∑ r, ∑ b, (p a * p b) * B (x r a) (x r b) := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ r, (p a * p b) * B (x r a) (x r b) := by
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a, ∑ b, (p a * p b) * ∑ r, B (x r a) (x r b) := by simp only [Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, (p a * p b) * K := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpair a b) (mul_nonneg (hp a) (hp b))
      _ = ∑ a, p a * ((∑ b, p b) * K) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = K := by rw [h1, one_mul, ← Finset.sum_mul, h1, one_mul]
  have hn : (0:ℝ) < Fintype.card R := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card R)
  have av : (∑ _ : R, K / (Fintype.card R : ℝ)) = K := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, div_mul_cancel₀ K hn.ne']
  obtain ⟨r, _, hr⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (bound.trans_eq av.symm)
  refine ⟨r, ?_, ?_, hr⟩
  · intro i
    simp only [mix_apply]
    exact ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hp a) (hcap r a i).1,
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcap r a i).2 (hp a)⟩
  · calc
      (∑ i, mix p (x r) i) = ∑ i, ∑ a, p a * x r a i := by simp only [mix_apply]
      _ = ∑ a, ∑ i, p a * x r a i := Finset.sum_comm
      _ = ∑ a, p a * m := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum, hmass r a]
      _ = m := by rw [← Finset.sum_mul, h1, one_mul]

end VegaMixture
#print axioms VegaMixture.exists_mixed_row
