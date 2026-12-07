import FieldRootExcluded
import FieldPhysicalPage02.lean

namespace Erdos132.FieldTables

theorem excluded_5377 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5377.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5377 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5377_0 indexing_5377_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5377

theorem excluded_5378 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5378.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5378 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5378_0 indexing_5378_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5378

theorem excluded_5379 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5379.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5379 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5379_0 indexing_5379_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5379

theorem excluded_5380 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5380.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5380 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5380_0 indexing_5380_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5380

theorem excluded_5381 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5381.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5381 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5381_0 indexing_5381_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5381

theorem excluded_5382 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5382.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5382 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5382_0 indexing_5382_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5382

theorem excluded_5383 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5383.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5383 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5383_0 indexing_5383_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5383

theorem excluded_5384 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5384.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5384 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5384_0 indexing_5384_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5384

end Erdos132.FieldTables
