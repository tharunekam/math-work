import FieldRootExcluded
import FieldPhysicalPage08.lean

namespace Erdos132.FieldTables

theorem excluded_5426 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5426.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5426 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5426_0 indexing_5426_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5426

theorem excluded_5427 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5427.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5427 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5427_0 indexing_5427_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5427

theorem excluded_5429 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5429.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5429 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5429_0 indexing_5429_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5429

theorem excluded_5430 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5430.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5430 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5430_0 indexing_5430_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5430

theorem excluded_5431 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5431.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5431 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5431_0 indexing_5431_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5431_1 indexing_5431_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5431

theorem excluded_5432 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5432.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5432 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5432_0 indexing_5432_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5432

theorem excluded_5433 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5433.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5433 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5433_0 indexing_5433_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5433

end Erdos132.FieldTables
