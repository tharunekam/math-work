import W863SegreChartCover
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differentiability and immersion of the registered affine Segre charts.
The lift is a polynomial in its complex affine parameters. The ambient inverse
uses only matrix-entry quotients on the nonzero diagonal chart, so differentiating
the exact left-inverse identity proves injectivity of the real derivative. -/

namespace W863SegreDifferential

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreAffine W863SegreChartCover
open scoped BigOperators

variable {a b : ℕ}

private theorem diff_ratio {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → ℂ} {x : F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  have hpair : DifferentiableAt ℝ (fun y => (f y, g y)) x := by
    fun_prop
  have hratio : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1 / z.2) (f x, g x) := by
    have h₁ : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.1) (f x, g x) := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.2) (f x, g x) := by fun_prop
    simpa only [div_eq_mul_inv] using h₁.fun_mul (h₂.fun_inv h)
  exact (hratio.restrictScalars ℝ).comp x hpair

theorem differentiable_lift (i : Fin (a + 1)) (j : Fin (b + 1)) :
    Differentiable ℂ (W863SegreAffine.lift i j) := by
  have left (r : Fin (a + 1)) :
      Differentiable ℂ (fun u : HChartSpace (a + b) => fill i (fun h => u (h.castAdd b)) r) := by
    by_cases h : r = i
    · subst r
      simp only [fill_same]
      fun_prop
    · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [fill_other] using
        (differentiable_apply (𝕜 := ℂ) (v.castAdd b) : Differentiable ℂ (fun u : HChartSpace (a + b) => u _))
  have right (r : Fin (b + 1)) :
      Differentiable ℂ (fun u : HChartSpace (a + b) => fill j (fun h => u (Fin.natAdd a h)) r) := by
    by_cases h : r = j
    · subst r
      simp only [fill_same]
      fun_prop
    · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq h
      simpa only [fill_other] using
        (differentiable_apply (𝕜 := ℂ) (Fin.natAdd a v) : Differentiable ℂ (fun u : HChartSpace (a + b) => u _))
  apply differentiable_pi.mpr
  intro k
  exact (left ((index a b).symm k).1).mul (right ((index a b).symm k).2)

theorem differentiableAt_projector {n : ℕ} (z : Coordinates n) (hz : z ≠ 0) :
    DifferentiableAt ℝ (@projPt n) z := by
  have hc (i : Fin (n + 1)) : DifferentiableAt ℝ (fun v : Coordinates n => v i) z :=
    differentiableAt_apply i z
  have hden : DifferentiableAt ℝ (fun v : Coordinates n => ∑ i, v i * star (v i)) z :=
    DifferentiableAt.fun_sum fun i _ => (hc i).mul (hc i).star
  apply differentiableAt_pi.mpr
  intro p
  exact diff_ratio ((hc p.1).mul (hc p.2).star) hden (sum_mul_star_ne_zero hz)

theorem differentiableAt_point (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    DifferentiableAt ℝ (fun v => projPt (W863SegreAffine.lift i j v)) u :=
  (differentiableAt_projector _ (lift_ne_zero i j u)).comp u
    ((differentiable_lift i j u).restrictScalars ℝ)

theorem differentiableAt_read (i : Fin (a + 1)) (j : Fin (b + 1))
    (M : HSpace (dim a b)) (hM : M ∈ ambientChart i j) :
    DifferentiableAt ℝ (W863SegreAffine.read i j) M := by
  let p := index a b (i, j)
  have hc (q : Fin (dim a b + 1) × Fin (dim a b + 1)) :
      DifferentiableAt ℝ (fun T : HSpace (dim a b) => T q) M :=
    differentiableAt_apply q M
  apply differentiableAt_pi.mpr
  intro k
  refine Fin.addCases (fun h => ?_) (fun h => ?_) k
  · simpa only [W863SegreAffine.read, Fin.append_left] using
      diff_ratio (hc (index a b (i.succAbove h, j), p)) (hc (p, p)) hM
  · simpa only [W863SegreAffine.read, Fin.append_right] using
      diff_ratio (hc (index a b (i, j.succAbove h), p)) (hc (p, p)) hM

theorem injective_fderiv (i : Fin (a + 1)) (j : Fin (b + 1)) (u : HChartSpace (a + b)) :
    Function.Injective (fderiv ℝ (fun v => projPt (W863SegreAffine.lift i j v)) u) := by
  let F := fun v => projPt (W863SegreAffine.lift i j v)
  let R := W863SegreAffine.read i j
  have inv : R ∘ F = id := funext (read_lift i j)
  have hc : fderiv ℝ (R ∘ F) u = (fderiv ℝ R (F u)).comp (fderiv ℝ F u) :=
    fderiv_comp u (differentiableAt_read i j _ (lift_in_chart i j u)) (differentiableAt_point i j u)
  rw [inv, fderiv_id] at hc
  have back (v : HChartSpace (a + b)) : fderiv ℝ R (F u) (fderiv ℝ F u v) = v :=
    (congrArg (fun l : HChartSpace (a + b) →L[ℝ] HChartSpace (a + b) => l v) hc).symm
  intro v w he
  exact (back v).symm.trans ((congrArg (fun z => fderiv ℝ R (F u) z) he).trans (back w))

end W863SegreDifferential
