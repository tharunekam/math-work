import FieldRootExcluded
import FieldPhysicalPage16.lean

namespace Erdos132.FieldTables

theorem excluded_5494 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5494.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5494 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5494_0 indexing_5494_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5494

theorem excluded_5495 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5495.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5495 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5495_0 indexing_5495_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5495

theorem excluded_5496 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5496.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5496 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5496_0 indexing_5496_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5496

theorem excluded_5497 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5497.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5497 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5497_0 indexing_5497_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5497

theorem excluded_5498 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5498.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5498 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5498_0 indexing_5498_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5498

theorem excluded_5499 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5499.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5499 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5499_0 indexing_5499_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5499

theorem excluded_5500 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5500.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5500 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5500_0 indexing_5500_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5500

theorem excluded_5501 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5501.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5501 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5501_0 indexing_5501_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5501

end Erdos132.FieldTables
