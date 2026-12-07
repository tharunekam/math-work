import FieldRootExcluded
import FieldPhysicalPage12.lean

namespace Erdos132.FieldTables

theorem excluded_5459 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5459.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5459 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5459_0 indexing_5459_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5459_1 indexing_5459_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5459

theorem excluded_5460 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5460.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5460 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5460_0 indexing_5460_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5460

theorem excluded_5461 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5461.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5461 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5461_0 indexing_5461_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5461

theorem excluded_5462 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5462.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5462 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5462_0 indexing_5462_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5462

theorem excluded_5463 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5463.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5463 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5463_0 indexing_5463_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5463

theorem excluded_5464 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5464.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5464 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5464_0 indexing_5464_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5464

theorem excluded_5465 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5465.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5465 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5465_0 indexing_5465_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5465

end Erdos132.FieldTables
