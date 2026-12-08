import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.RealOrderDrop

/-- Squared projection of a real row against a rotated true character. The double-angle
sum is the Fourier term of the original support at twice the nonzero frequency. -/
theorem double_angle_projection {X : Type*} (S : Finset X) (g angle : X → ℝ) :
    2 * (∑ x ∈ S, g x * Real.cos (angle x))^2 ≤
      (∑ x ∈ S, (g x)^2) *
        ((S.card : ℝ) + ∑ x ∈ S, Real.cos (2 * angle x)) := by
  have moment :
      (S.card : ℝ) + ∑ x ∈ S, Real.cos (2 * angle x) =
        2 * ∑ x ∈ S, (Real.cos (angle x))^2 := by
    have point (x : X) : 1 + Real.cos (2 * angle x) = 2 * (Real.cos (angle x))^2 := by
      rw [Real.cos_two_mul]
      ring
    calc
      _ = ∑ x ∈ S, (1 + Real.cos (2 * angle x)) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by simp_rw [point]; rw [Finset.mul_sum]
  rw [moment]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S g (fun x => Real.cos (angle x))
  linarith only [cs]

/-- Two opposite frequency atoms, when distinct and equal, each use at most half the
full Parseval mass. No Fourier model or prior choice of maximizer is involved. -/
theorem opposite_atoms_half {X : Type*} [Fintype X] {i j : X} (distinct : i ≠ j)
    (m : X → ℝ) (pos : ∀ x, 0 ≤ m x) (same : m i = m j) :
    2 * m i ≤ ∑ x, m x := by
  classical
  have sub : ({i, j} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
  have both : ∑ x ∈ ({i, j} : Finset X), m x ≤ ∑ x, m x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x)
  rw [Finset.sum_pair distinct] at both
  linarith only [both, same]

/-- Fourth-moment reduction with the zero atom retained separately. The other
atoms are the actual squared Fourier coefficients of one derivative row. -/
theorem fourth_moment_from_atom_bound {X : Type*} (nonzero : Finset X) (mass : X → ℝ)
    {λ v z : ℝ} (rate : 0 ≤ λ) (zeroPos : 0 ≤ z) (zeroBound : z ≤ v)
    (positive : ∀ x ∈ nonzero, 0 ≤ mass x)
    (bounded : ∀ x ∈ nonzero, mass x ≤ λ * v)
    (parseval : ∑ x ∈ nonzero, mass x = v - z) :
    z^2 + ∑ x ∈ nonzero, (mass x)^2 ≤ λ * v^2 + (1 - λ) * z^2 := by
  have rest : ∑ x ∈ nonzero, (mass x)^2 ≤ λ * v * (v - z) := by
    rw [← parseval, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    simpa only [pow_two] using
      mul_le_mul_of_nonneg_right (bounded x hx) (positive x hx)
  have correction := mul_nonneg rate (mul_nonneg zeroPos (sub_nonneg.mpr zeroBound))
  nlinarith only [rest, correction]

/-- The true-row fourth-moment inequality averaged over all physical derivative shifts,
with an arbitrary nonnegative measure and the explicit maximum squared zero mass. -/
theorem average_original_order_drop {H : Type*} (rows : Finset H) (weight v z c : H → ℝ)
    {λ cap : ℝ} (rate : λ ≤ 1) (positive : ∀ h ∈ rows, 0 ≤ weight h)
    (zeroPos : ∀ h ∈ rows, 0 ≤ z h) (zeroBound : ∀ h ∈ rows, z h ≤ cap)
    (fourth : ∀ h ∈ rows, c h ≤ λ * (v h)^2 + (1 - λ) * (z h)^2) :
    ∑ h ∈ rows, weight h * c h ≤
      λ * (∑ h ∈ rows, weight h * (v h)^2) +
        ((1 - λ) * cap) * (∑ h ∈ rows, weight h * z h) := by
  have point (h : H) (hh : h ∈ rows) :
      c h ≤ λ * (v h)^2 + (1 - λ) * (cap * z h) := by
    apply (fourth h hh).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr rate)
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (zeroBound h hh) (zeroPos h hh)
  have rearrange (h : H) : weight h * (λ * (v h)^2 + (1 - λ) * (cap * z h)) =
      λ * (weight h * (v h)^2) + ((1 - λ) * cap) * (weight h * z h) := by ring
  calc
    _ ≤ ∑ h ∈ rows, weight h * (λ * (v h)^2 + (1 - λ) * (cap * z h)) :=
      Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (point h hh) (positive h hh)
    _ = _ := by simp_rw [rearrange]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- The square of the signed original coloring, including all points outside its interval. -/
theorem square_original_coloring {X : Type*} (I R : Set X) (inside : R ⊆ I) (δ : ℝ) (x : X) :
    (R.indicator (1 : X → ℝ) x - δ * I.indicator (1 : X → ℝ) x)^2 =
      (1 - 2 * δ) * (R.indicator (1 : X → ℝ) x - δ * I.indicator (1 : X → ℝ) x) +
        δ * (1 - δ) * I.indicator (1 : X → ℝ) x := by
  classical
  by_cases hi : x ∈ I
  · by_cases hr : x ∈ R
    · simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hi, Pi.one_apply]
      ring
    · simp only [Set.indicator_of_notMem hr, Set.indicator_of_mem hi, Pi.one_apply]
      ring
  · have hr : x ∉ R := fun hx => hi (inside hx)
    simp [hi, hr]

end E138Regularity.RealOrderDrop
