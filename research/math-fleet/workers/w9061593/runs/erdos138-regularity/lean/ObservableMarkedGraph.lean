import CubicInverseCore

namespace E138Regularity.Higher

open Finset
open scoped BigOperators

/-- Both target vertices in a dependent-random-choice second moment use
the same independent sequence of original left witnesses. -/
noncomputable def weighted_pair_probes {I X : Type*} [Fintype I]
    (p : I → ℝ) (R : I → X → ℝ) (x y : X) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ i, (p i * R i x * R i y) * weighted_pair_probes p R x y n

theorem weighted_pair_probe_moment {I X : Type*} [Fintype I]
    (p : I → ℝ) (R : I → X → ℝ) (x y : X) (n : ℕ) :
    weighted_pair_probes p R x y n = (∑ i, p i * R i x * R i y)^n := by
  induction n with
  | zero => simp [weighted_pair_probes]
  | succ n ih =>
    simp only [weighted_pair_probes, ih, ← Finset.sum_mul, pow_succ]
    ring

/-- Four popular sums with fixed endpoints distinguish all chosen paths. -/
theorem recover_popular_sum_path {G : Type*} [AddCommGroup G]
    (x i w j i' w' j' : G) (h₁ : i+x=i'+x) (h₂ : i+w=i'+w')
    (h₃ : j+w=j'+w') : i=i' ∧ w=w' ∧ j=j' := by
  have hi : i=i' := add_right_cancel h₁
  subst i'
  have hw : w=w' := add_left_cancel h₂
  subst w'
  exact ⟨rfl,rfl,add_right_cancel h₃⟩

/-- Conditional output averaging preserves a distinguished tuple of real
original marks without imposing equality of its choices across directions. -/
theorem marked_spectrum_keeps_tuple {I : Type*} [Fintype I]
    (weight amplitude : I → ℝ) (w : I) (hw : ∀ i, 0 ≤ weight i) :
    weight w * (amplitude w)^2 ≤ ∑ i, weight i * (amplitude i)^2 := by
  exact Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (Finset.mem_univ w)

/-- Absolute conditional Fourier weights suffice for the transverse graph
bound, including phase-modulated original incidence tests. -/
theorem norm_complex_spectral_mixture {I : Type*} [Fintype I]
    (c a : I → ℂ) : ‖∑ i, c i * a i‖ ≤ ∑ i, ‖c i‖ * ‖a i‖ := by
  calc
    _ ≤ ∑ i, ‖c i*a i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul]

end E138Regularity.Higher
