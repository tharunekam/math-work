import WilsonHolonomy
import WilsonFiniteMoments
import WilsonRigidity

namespace W9061591.WilsonFinite

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory
open W9061591.WilsonConstruction

/-- A genuine plaquette in a noncollapsed finite lattice has strictly positive
squared fluctuation about every complex constant at every finite coupling. -/
theorem plaquette_fluctuation_pos (g : GaugeGroup) (simple : g.IsSimple)
    {l : ℕ+} (large : 1 < l.val) (x : Site l) (i j : Axis) (distinct : i ≠ j)
    (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [Measure.IsOpenPosMeasure haar] (c : ℂ) :
    0 < ∫ U, ‖(plaquette U x i j).val.val.trace - c‖^2 ∂wilsonLaw g l β haar := by
  obtain ⟨u, hu⟩ := nontrivial_image_of_simple g simple
  obtain ⟨U, hU⟩ := plaquette_surjective (g := g) large x i j distinct u
  obtain ⟨V, hV⟩ := plaquette_surjective (g := g) large x i j distinct 1
  change plaquette U x i j = u at hU
  change plaquette V x i j = 1 at hV
  have continuous_holonomy : Continuous (fun W : Configuration g l => plaquette W x i j) := by
    unfold plaquette
    fun_prop
  apply squared_fluctuation_pos β haar _ ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_holonomy)).matrix_trace) (U := U) (V := V) _ c
  intro h
  change (plaquette U x i j).val.val.trace = (plaquette V x i j).val.val.trace at h
  rw [hU, hV] at h
  apply hu
  apply (WilsonRigidity.re_trace_eq_dimension_iff u).mp
  exact (congrArg Complex.re h).trans ((WilsonRigidity.re_trace_eq_dimension_iff (1 : g.image)).mpr rfl)

end W9061591.WilsonFinite
