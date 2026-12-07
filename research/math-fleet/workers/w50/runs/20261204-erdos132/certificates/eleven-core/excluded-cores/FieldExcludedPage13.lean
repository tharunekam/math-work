import FieldRootExcluded
import FieldPhysicalPage13.lean

namespace Erdos132.FieldTables

theorem excluded_5466 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5466.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5466 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5466_0 indexing_5466_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5466

theorem excluded_5467 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5467.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5467 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5467_0 indexing_5467_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5467

theorem excluded_5468 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5468.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5468 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5468_0 indexing_5468_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5468

theorem excluded_5472 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5472.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5472 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5472_0 indexing_5472_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5472

theorem excluded_5473 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5473.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5473 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5473_0 indexing_5473_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5473

theorem excluded_5474 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5474.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5474 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5474_0 indexing_5474_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5474

theorem excluded_5475 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5475.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5475 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5475_0 indexing_5475_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5475

theorem excluded_5476 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5476.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5476 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5476_0 indexing_5476_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5476

end Erdos132.FieldTables
