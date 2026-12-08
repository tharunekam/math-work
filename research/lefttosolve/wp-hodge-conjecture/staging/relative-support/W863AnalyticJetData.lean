import W863AnalyticGraphSections
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Staged: derive the differentiable jet data from the analytic atlas
itself and ensure the selected coefficient is nonzero. Native check pending. -/
namespace W863JetGraph

/-- Analytic coordinate germs supply both real differentiability assumptions
of the jet incidence argument, using the actual complex Fréchet derivative. -/
theorem analytic_graph_jet_data {d m : ℕ}
    (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → Fin m → ℂ)
    (ha : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun x => f x i) z) :
    DifferentiableOn ℝ f U ∧
    (∀ z ∈ U, ∀ i, HasFDerivAt (fun x => f x i)
      (fderiv ℂ (fun x => f x i) z) z) ∧
    (∀ l i, DifferentiableOn ℝ
      (fun z => fderiv ℂ (fun x => f x i) z (Pi.single l 1)) U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    exact (ha z hz i).differentiableAt.restrictScalars ℝ
  · intro z hz i
    exact (ha z hz i).differentiableAt.hasFDerivAt
  · intro l i z hz
    have hd : DifferentiableAt ℂ
        (fderiv ℂ (fun x => f x i)) z :=
      (ha z hz i).fderiv.differentiableAt
    have he : DifferentiableAt ℂ
        (fun x => fderiv ℂ (fun t => f t i) x (Pi.single l 1)) z :=
      hd.clm_apply (differentiableAt_const (Pi.single l 1))
    exact (he.restrictScalars ℝ).differentiableWithinAt

/-- The coefficient avoiding every singular jet is a genuine nonzero
hyperplane coefficient, provided one chart contains a point and the
coefficient transports preserve zero. -/
theorem exists_nonzero_analytic_jet_avoider {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (ha : ∀ a z, z ∈ U a → ∀ i, AnalyticAt ℂ (fun x => f a x i) z)
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y)
    (hzero : ∀ a, toLocal a 0 = 0)
    (hchart : ∃ a z, z ∈ U a) :
    ∃ y : Coeff d m, y ≠ 0 ∧ ∀ a z, z ∈ U a →
      ¬ SingularJet z (f a z)
        (fun l i => fderiv ℂ (fun x => f a x i) z (Pi.single l 1))
        (toLocal a y) := by
  have hd := fun a => analytic_graph_jet_data (U a) (f a) (ha a)
  obtain ⟨y, hy⟩ := exists_global_nonsingular_jet_w863 U f
    (fun a z l i => fderiv ℂ (fun x => f a x i) z (Pi.single l 1))
    toGlobal toLocal hU (fun a => (hd a).1)
    (fun a => (hd a).2.2) hGlobal hInv
  refine ⟨y, ?_, hy⟩
  intro he
  obtain ⟨a, z, hz⟩ := hchart
  apply hy a z hz
  rw [he, hzero a]
  simp [SingularJet]

/-- The integrated local analytic level theorem needs no separately
specified derivative fields or real differentiability of those fields. -/
theorem exists_nonzero_analytic_graph_levels {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (ha : ∀ a z, z ∈ U a → ∀ i, AnalyticAt ℂ (fun x => f a x i) z)
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y)
    (hzero : ∀ a, toLocal a 0 = 0)
    (hchart : ∃ a z, z ∈ U a) :
    ∃ y : Coeff d m, y ≠ 0 ∧ ∀ a z, z ∈ U a →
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
  obtain ⟨y, hy0, hy⟩ := exists_nonzero_analytic_jet_avoider U f
    toGlobal toLocal hU ha hGlobal hInv hzero hchart
  refine ⟨y, hy0, ?_⟩
  intro a z hz hs
  let A : Fin m → ((Fin d → ℂ) →L[ℂ] ℂ) :=
    fun i => fderiv ℂ (fun x => f a x i) z
  have hA : ∀ i, HasFDerivAt (fun x => f a x i) (A i) z :=
    (analytic_graph_jet_data (U a) (f a) (ha a)).2.1 z hz
  obtain ⟨j, hj⟩ := exists_pivot_of_not_singularJet (f a)
    (toLocal a y) z A (hy a z hz) hs
  refine ⟨j, ?_⟩
  exact W863NormalChart.exists_analytic_level_param_pivot
    (graphSection (f a) (toLocal a y))
    (graphSectionLinear A (toLocal a y)) z j
    (graphSection_analyticAt (f a) (toLocal a y) z (ha a z hz))
    (graphSection_hasFDerivAt (f a) (toLocal a y) z A hA) hs hj

end W863JetGraph
