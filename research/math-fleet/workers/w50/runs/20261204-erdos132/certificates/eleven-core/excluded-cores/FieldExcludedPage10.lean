import FieldRootExcluded
import FieldPhysicalPage10.lean

namespace Erdos132.FieldTables

theorem excluded_5442 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5442.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5442 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5442_0 indexing_5442_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5442

theorem excluded_5443 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5443.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5443 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5443_0 indexing_5443_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5443

theorem excluded_5444 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5444.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5444 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5444_0 indexing_5444_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5444

theorem excluded_5446 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5446.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5446 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5446_0 indexing_5446_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5446

theorem excluded_5447 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5447.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5447 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5447_0 indexing_5447_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5447

theorem excluded_5448 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5448.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5448 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5448_0 indexing_5448_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5448

theorem excluded_5449 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5449.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5449 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5449_0 indexing_5449_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5449

theorem excluded_5451 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5451.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5451 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5451_0 indexing_5451_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5451_1 indexing_5451_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5451

end Erdos132.FieldTables
