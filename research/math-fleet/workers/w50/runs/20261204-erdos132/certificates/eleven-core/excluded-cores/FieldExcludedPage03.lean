import FieldRootExcluded
import FieldPhysicalPage03.lean

namespace Erdos132.FieldTables

theorem excluded_5385 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5385.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5385 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5385_0 indexing_5385_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5385

theorem excluded_5386 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5386.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5386 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5386_0 indexing_5386_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5386

theorem excluded_5387 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5387.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5387 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5387_0 indexing_5387_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5387

theorem excluded_5388 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5388.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5388 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5388_0 indexing_5388_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5388

theorem excluded_5389 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5389.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5389 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5389_0 indexing_5389_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5389

theorem excluded_5390 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5390.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5390 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5390_0 indexing_5390_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5390

theorem excluded_5391 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5391.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5391 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5391_0 indexing_5391_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5391

theorem excluded_5392 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5392.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5392 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5392_0 indexing_5392_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5392

end Erdos132.FieldTables
