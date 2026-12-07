import FieldRootExcluded
import FieldPhysicalPage17.lean

namespace Erdos132.FieldTables

theorem excluded_5502 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5502.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5502 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5502_0 indexing_5502_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5502

theorem excluded_5503 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5503.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5503 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5503_0 indexing_5503_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5503

theorem excluded_5504 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5504.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5504 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5504_0 indexing_5504_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5504

theorem excluded_5505 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5505.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5505 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5505_0 indexing_5505_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5505

theorem excluded_5506 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5506.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5506 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5506_0 indexing_5506_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5506

theorem excluded_5507 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5507.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5507 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5507_0 indexing_5507_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5507

theorem excluded_5508 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5508.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5508 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5508_0 indexing_5508_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5508

theorem excluded_5509 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5509.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5509 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5509_0 indexing_5509_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5509

end Erdos132.FieldTables
