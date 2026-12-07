import WilsonHaar
import WilsonGaugeCovariance

/-!
# A regular finite Wilson family with unrestricted local observables

The token type contains every insertion system satisfying the registered
continuity, site-gauge invariance and finite uniform stencil conditions.
The mesh is 1/(N+2); the chosen positive running slope holds exactly.
-/

namespace W9061591.WilsonConstruction

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set

def scale (j : ℕ) : ℕ+ := ⟨j+2, by omega⟩

theorem scale_strict : StrictMono (fun j => (scale j).val) := by
  intro i j h
  change i+2 < j+2
  omega

abbrev latticeSize (N p : ℕ) : ℕ+ := scale p * scale N

/-- Tokens may depend on the mesh, physical volume and marked site, with
a finite mesh-independent stencil. -/
structure LocalObservable (g : GaugeGroup) where
  value (N p : ℕ) : Site (latticeSize N p) → Configuration g (latticeSize N p) → ℂ
  continuous (N p : ℕ) (x : Site (latticeSize N p)) : Continuous (value N p x)
  invariant (N p : ℕ) (x : Site (latticeSize N p))
      (t : Site (latticeSize N p) → g.image) (U : Configuration g (latticeSize N p)) :
    value N p x (WilsonGauge.transform t U) = value N p x U
  localSupport : ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (latticeSize N p)),
    let sites := stencil.image fun z => (fun i => (z i : ZMod (latticeSize N p).val)) + x
    ∀ U V, (∀ e, e.1 ∈ sites → e.1 + Pi.single e.2 1 ∈ sites → U e = V e) →
      value N p x U = value N p x V

noncomputable def family (g : GaugeGroup) (s : ℝ) (μ : Measure g.image)
    (prob : IsProbabilityMeasure μ) (haar : μ.IsHaarMeasure) : WilsonFamily g where
  period := scale
  denominator := scale
  periodStrict := scale_strict
  denominatorStrict := scale_strict
  beta N _ := s * Real.log ((scale N).val : ℝ)
  haar := μ
  probability := prob
  invariantHaar := haar
  Token := LocalObservable g
  insertion N p v x := v.value N p x

theorem family_regular (g : GaugeGroup) (s : ℝ) (hs : 0 < s) (μ : Measure g.image)
    (prob : IsProbabilityMeasure μ) (haar : μ.IsHaarMeasure) :
    WilsonRegularity (family g s μ prob haar) := by
  constructor
  · refine ⟨s,hs,?_⟩
    intro ε hε
    filter_upwards with N
    intro p
    have hN : 1 < ((scale N).val : ℝ) := by
      change 1 < ((N+2 : ℕ) : ℝ)
      exact_mod_cast (show 1 < N+2 by omega)
    have hl := (Real.log_pos hN).ne'
    change |s * Real.log ((scale N).val : ℝ) /
      Real.log ((((scale N).val : ℝ)⁻¹)⁻¹) - s| < ε
    simpa only [inv_inv, mul_div_cancel_right₀ _ hl, sub_self, abs_zero] using hε
  · intro N p v x
    exact v.continuous N p x
  · intro N p v x t U
    exact v.invariant N p x t U
  · intro v
    exact v.localSupport

theorem exists_regular (g : GaugeGroup) (s : ℝ) (hs : 0 < s) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      (∀ N p, C.beta N p = s * Real.log ((scale N).val : ℝ)) ∧ C.Token = LocalObservable g := by
  obtain ⟨μ,⟨prob,haar⟩,_⟩ := WilsonHaar.existsUnique_probability_haar g
  exact ⟨family g s μ prob haar,family_regular g s hs μ prob haar,fun _ _ => rfl,rfl⟩

end W9061591.WilsonConstruction
