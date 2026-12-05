import SpatialGramIdentity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace W91.SingerLagGram

/-- The real cosine kernel is positive semidefinite on any finite family. -/
theorem cosine_gram_nonnegative {I : Type*} [Fintype I] (w angle : I → ℝ) :
    0 ≤ ∑ i, ∑ j, w i*w j*Real.cos (angle i-angle j) := by
  have term (i j : I) :
      w i*w j*Real.cos (angle i-angle j) =
      (w i*Real.cos (angle i))*(w j*Real.cos (angle j))+
      (w i*Real.sin (angle i))*(w j*Real.sin (angle j)) := by
    rw [Real.cos_sub]
    ring
  calc
    0 ≤ (∑ i, w i*Real.cos (angle i))^2+(∑ i, w i*Real.sin (angle i))^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp only [W38.SpatialQuartic.sum_square, term, Finset.sum_add_distrib]

/-- A finite nonnegative weighted average of centered phase Gramians. -/
theorem stationary_gram {Ω I : Type*} [Fintype Ω] [Fintype I]
    (weights : Ω → ℝ) (hw : ∀ a, 0 ≤ weights a)
    (angle : Ω → I → ℝ) (kernel : I → I → ℝ)
    (hkernel : ∀ i j, kernel i j =
      ∑ a, weights a*Real.cos (angle a i-angle a j)) :
    0 ≤ ∑ i, ∑ j, kernel i j := by
  have positive (a : Ω) : 0 ≤ ∑ i, ∑ j, Real.cos (angle a i-angle a j) := by
    simpa only [one_mul] using cosine_gram_nonnegative (fun _ : I => (1:ℝ)) (angle a)
  calc
    0 ≤ ∑ a, weights a*(∑ i, ∑ j, Real.cos (angle a i-angle a j)) :=
      Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (positive a)
    _ = ∑ i, ∑ j, kernel i j := by
      simp only [Finset.mul_sum, hkernel]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

/-- In a nine-point block, the positive lags have multiplicities eight to one. -/
noncomputable def nineScore (c : ℕ → ℝ) : ℝ :=
  9+2*(8*c 1+7*c 2+6*c 3+5*c 4+4*c 5+3*c 6+2*c 7+c 8)

private theorem nine_lag_counts (c : ℕ → ℝ) :
    (∑ i : Fin 9, ∑ j : Fin 9, c (i.val-j.val+(j.val-i.val))) =
    9*c 0+2*(8*c 1+7*c 2+6*c 3+5*c 4+4*c 5+3*c 6+2*c 7+c 8) := by
  norm_num [Fin.sum_univ_succ] <;> ring

/-- Apply this with angle at i equal to t times the position minus t times i. -/
theorem nine_stationary_lags {Ω : Type*} [Fintype Ω]
    (weights : Ω → ℝ) (hw : ∀ a, 0 ≤ weights a)
    (angle : Ω → Fin 9 → ℝ) (c : ℕ → ℝ) (hzero : c 0=1)
    (hstation : ∀ i j : Fin 9, c (i.val-j.val+(j.val-i.val)) =
      ∑ a, weights a*Real.cos (angle a i-angle a j)) :
    0 ≤ nineScore c := by
  have h := stationary_gram weights hw angle
    (fun i j : Fin 9 => c (i.val-j.val+(j.val-i.val))) hstation
  rw [nine_lag_counts,hzero,mul_one] at h
  exact h

/-- Multiplying all off-diagonal Fourier coefficients by one damping factor
in [0,1] preserves positivity; uniform symmetric smoothing has this form. -/
theorem nine_damped (c : ℕ → ℝ) (b : ℝ) (h₀ : 0≤b) (h₁ : b≤1)
    (hc : 0≤nineScore c) : 0≤nineScore (fun j => b*c j) := by
  have he : nineScore (fun j => b*c j) = 9*(1-b)+b*nineScore c := by
    unfold nineScore
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h₁)) (mul_nonneg h₀ hc)

end W91.SingerLagGram
