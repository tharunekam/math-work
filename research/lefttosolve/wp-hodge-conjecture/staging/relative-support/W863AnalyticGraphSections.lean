import W863JetAvoidance
import W863JetSectionDerivative
import W863PivotKernel
import Mathlib.Analysis.Analytic.Constructions

/-! Staged integration: countable graph-atlas jet avoidance now supplies
pointwise analytic hypersurface parametrizations for one coefficient.
No native verdict and no claim of geometric instantiation. -/
namespace W863JetGraph
open scoped BigOperators

theorem graphSection_analyticAt {d m : ℕ}
    (f : (Fin d → ℂ) → Fin m → ℂ) (a : Coeff d m)
    (z : Fin d → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (fun x => f x i) z) :
    AnalyticAt ℂ (graphSection f a) z := by
  have hc : AnalyticAt ℂ (fun _ : Fin d → ℂ => a.1) z :=
    analyticAt_const
  have hp : AnalyticAt ℂ
      (fun x : Fin d → ℂ => ∑ l : Fin d, a.2.1 l * x l) z := by
    apply Finset.analyticAt_fun_sum
    intro l _
    have h : AnalyticAt ℂ (fun x : Fin d → ℂ => x l) z :=
      (ContinuousLinearMap.proj l : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt z
    exact analyticAt_const.mul h
  have hn : AnalyticAt ℂ
      (fun x : Fin d → ℂ => ∑ i : Fin m, a.2.2 i * f x i) z := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul (hf i)
  exact (hc.add hp).add hn

/-- At a nonsingular zero a pivot exists directly from the negated jet
equations, without a separate basis expansion of a functional. -/
theorem exists_pivot_of_not_singularJet {d m : ℕ}
    (f : (Fin d → ℂ) → Fin m → ℂ) (a : Coeff d m)
    (z : Fin d → ℂ)
    (A : Fin m → ((Fin d → ℂ) →L[ℂ] ℂ))
    (h : ¬ SingularJet z (f z) (fun l i => A i (Pi.single l 1)) a)
    (hz : graphSection f a z = 0) :
    ∃ j : Fin d, graphSectionLinear A a (Pi.single j 1) ≠ 0 := by
  by_contra he
  apply h
  refine ⟨hz, ?_⟩
  intro j
  have hj : graphSectionLinear A a (Pi.single j 1) = 0 := by
    by_contra hn
    exact he ⟨j, hn⟩
  exact (graphSectionLinear_axis A a j).symm.trans hj

/-- A single global coefficient works at every zero in every chart. The
free-coordinate index is allowed to depend on the chart and zero. -/
theorem exists_global_analytic_graph_levels {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (A : ι → (Fin d → ℂ) → Fin m → ((Fin d → ℂ) →L[ℂ] ℂ))
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (hf : ∀ a, DifferentiableOn ℝ (f a) (U a))
    (ha : ∀ a z, z ∈ U a → ∀ i, AnalyticAt ℂ (fun x => f a x i) z)
    (hA : ∀ a z, z ∈ U a → ∀ i,
      HasFDerivAt (fun x => f a x i) (A a z i) z)
    (hD : ∀ a l i, DifferentiableOn ℝ
      (fun z => A a z i (Pi.single l 1)) (U a))
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y) :
    ∃ y : Coeff d m, ∀ a z, z ∈ U a →
      graphSection (f a) (toLocal a y) z = 0 →
      ∃ (j : Fin d)
        (V : Set ({i : Fin d // i ≠ j} → ℂ))
        (W : Set (Fin d → ℂ))
        (φ : ({i : Fin d // i ≠ j} → ℂ) → (Fin d → ℂ))
        (ψ : (Fin d → ℂ) → ({i : Fin d // i ≠ j} → ℂ)),
        IsOpen V ∧ IsOpen W ∧ 0 ∈ V ∧ z ∈ W ∧
        φ 0 = z ∧ ψ z = 0 ∧
        AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ ψ z ∧
        φ '' V = W ∩ {x | graphSection (f a) (toLocal a y) x = 0} ∧
        (∀ k ∈ V, ψ (φ k) = k) ∧
        (∀ x ∈ W ∩ {x | graphSection (f a) (toLocal a y) x = 0},
          φ (ψ x) = x) := by
  obtain ⟨y, hy⟩ := exists_global_nonsingular_jet_w863 U f
    (fun a z l i => A a z i (Pi.single l 1))
    toGlobal toLocal hU hf hD hGlobal hInv
  refine ⟨y, ?_⟩
  intro a z hz hzero
  obtain ⟨j, hj⟩ := exists_pivot_of_not_singularJet (f a)
    (toLocal a y) z (A a z) (hy a z hz) hzero
  refine ⟨j, ?_⟩
  exact W863NormalChart.exists_analytic_level_param_pivot
    (graphSection (f a) (toLocal a y))
    (graphSectionLinear (A a z) (toLocal a y)) z j
    (graphSection_analyticAt (f a) (toLocal a y) z (ha a z hz))
    (graphSection_hasFDerivAt (f a) (toLocal a y) z (A a z) (hA a z hz))
    hzero hj

end W863JetGraph
