import FieldRootExcluded
import FieldPhysicalPage01.lean

namespace Erdos132.FieldTables

theorem excluded_5368 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5368.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5368 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5368_0 indexing_5368_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5368_1 indexing_5368_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5368

theorem excluded_5369 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5369.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5369 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5369_0 indexing_5369_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5369

theorem excluded_5371 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5371.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5371 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5371_0 indexing_5371_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5371

theorem excluded_5372 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5372.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5372 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5372_0 indexing_5372_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5372

theorem excluded_5374 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5374.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5374 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5374_0 indexing_5374_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5374

theorem excluded_5375 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5375.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5375 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5375_0 indexing_5375_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5375

theorem excluded_5376 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5376.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5376 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5376_0 indexing_5376_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5376

end Erdos132.FieldTables
