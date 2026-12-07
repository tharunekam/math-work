import FieldRootExcluded
import FieldPhysicalPage05.lean

namespace Erdos132.FieldTables

theorem excluded_5402 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5402.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5402 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5402_0 indexing_5402_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5402

theorem excluded_5403 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5403.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5403 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5403_0 indexing_5403_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5403

theorem excluded_5404 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5404.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5404 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5404_0 indexing_5404_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5404

theorem excluded_5405 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5405.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5405 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5405_0 indexing_5405_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5405

theorem excluded_5406 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5406.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5406 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5406_0 indexing_5406_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5406

theorem excluded_5407 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5407.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5407 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5407_0 indexing_5407_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5407

theorem excluded_5408 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5408.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5408 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5408_0 indexing_5408_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5408

theorem excluded_5409 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5409.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5409 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5409_0 indexing_5409_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5409

end Erdos132.FieldTables
