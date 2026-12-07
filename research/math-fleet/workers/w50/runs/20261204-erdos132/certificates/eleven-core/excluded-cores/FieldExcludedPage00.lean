import FieldRootExcluded
import FieldPhysicalPage00.lean

namespace Erdos132.FieldTables

theorem excluded_5360 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5360.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5360 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5360_0 indexing_5360_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5360

theorem excluded_5361 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5361.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5361 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5361_0 indexing_5361_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5361

theorem excluded_5362 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5362.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5362 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5362_0 indexing_5362_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5362

theorem excluded_5363 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5363.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5363 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5363_0 indexing_5363_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5363

theorem excluded_5365 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5365.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5365 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5365_0 indexing_5365_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5365

theorem excluded_5366 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5366.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5366 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5366_0 indexing_5366_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5366

theorem excluded_5367 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5367.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5367 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5367_0 indexing_5367_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5367_1 indexing_5367_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5367

end Erdos132.FieldTables
