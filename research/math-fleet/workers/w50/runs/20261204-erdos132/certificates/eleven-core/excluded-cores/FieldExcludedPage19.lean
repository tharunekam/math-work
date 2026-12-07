import FieldRootExcluded
import FieldPhysicalPage19.lean

namespace Erdos132.FieldTables

theorem excluded_5518 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5518.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5518 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5518_0 indexing_5518_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5518

theorem excluded_5519 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5519.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5519 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5519_0 indexing_5519_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5519

theorem excluded_5520 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5520.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5520 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5520_0 indexing_5520_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5520

theorem excluded_5521 : RootExcluded 9 Erdos132.ElevenSpectrum.Root5521.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5521 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5521_0 indexing_5521_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5521

theorem excluded_5522 : RootExcluded 9 Erdos132.ElevenSpectrum.Root5522.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5522 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5522_0 indexing_5522_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5522

theorem excluded_5523 : RootExcluded 9 Erdos132.ElevenSpectrum.Root5523.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5523 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5523_0 indexing_5523_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5523

theorem excluded_5524 : RootExcluded 9 Erdos132.ElevenSpectrum.Root5524.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5524 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5524_0 indexing_5524_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5524

end Erdos132.FieldTables
