import FieldRootExcluded
import FieldPhysicalPage14.lean

namespace Erdos132.FieldTables

theorem excluded_5477 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5477.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5477 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5477_0 indexing_5477_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5477

theorem excluded_5478 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5478.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5478 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5478_0 indexing_5478_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5478

theorem excluded_5479 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5479.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5479 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5479_0 indexing_5479_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5479

theorem excluded_5480 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5480.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5480 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5480_0 indexing_5480_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5480

theorem excluded_5481 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5481.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5481 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5481_0 indexing_5481_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5481

theorem excluded_5482 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5482.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5482 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5482_0 indexing_5482_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5482

theorem excluded_5484 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5484.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5484 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5484_0 indexing_5484_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5484

theorem excluded_5485 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5485.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5485 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5485_0 indexing_5485_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5485

end Erdos132.FieldTables
