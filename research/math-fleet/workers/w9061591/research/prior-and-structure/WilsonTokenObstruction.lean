import WilsonTokenCardinality
import WilsonBareTraceConvergence
import Mathlib.Analysis.Real.Cardinality

namespace W9061591.WilsonReconstruction
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory

theorem tokens_uncountable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    (R : T.Reconstructed) : Uncountable C.Token := by
  obtain ⟨e⟩ := complex_token_embedding R
  have inc : Function.Injective (fun x : ℝ => (x : ℂ)) := fun _ _ h => congrArg Complex.re h
  exact (e.injective.comp inc).uncountable

theorem countable_tokens_exclude_reconstruction {g : GaugeGroup} {C : WilsonFamily g}
    [Countable C.Token] (T : Hierarchy C) : ¬ T.Reconstructed :=
  fun R => not_uncountable (tokens_uncountable R)

theorem bare_trace_excludes_reconstruction (g : GaugeGroup) (s : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (T : Hierarchy (WilsonUV.bareTraceFamily g s haar)) : ¬ T.Reconstructed := by
  haveI : Countable (WilsonUV.bareTraceFamily g s haar).Token := inferInstanceAs (Countable Directions)
  exact countable_tokens_exclude_reconstruction T

end W9061591.WilsonReconstruction
