import FieldRootExcluded
import FieldPhysicalPage06.lean

namespace Erdos132.FieldTables

theorem excluded_5410 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5410.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5410 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5410_0 indexing_5410_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5410

theorem excluded_5411 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5411.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5411 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5411_0 indexing_5411_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5411

theorem excluded_5412 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5412.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5412 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5412_0 indexing_5412_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5412

theorem excluded_5413 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5413.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5413 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5413_0 indexing_5413_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5413

theorem excluded_5414 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5414.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5414 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5414_0 indexing_5414_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5414

theorem excluded_5415 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5415.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5415 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5415_0 indexing_5415_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5415

theorem excluded_5416 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5416.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5416 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5416_0 indexing_5416_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5416

theorem excluded_5417 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5417.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5417 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5417_0 indexing_5417_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5417

end Erdos132.FieldTables
