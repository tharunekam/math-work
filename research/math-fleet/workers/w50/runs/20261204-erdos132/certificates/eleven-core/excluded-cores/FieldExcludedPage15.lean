import FieldRootExcluded
import FieldPhysicalPage15.lean

namespace Erdos132.FieldTables

theorem excluded_5486 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5486.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5486 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5486_0 indexing_5486_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5486

theorem excluded_5487 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5487.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5487 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5487_0 indexing_5487_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5487

theorem excluded_5488 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5488.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5488 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5488_0 indexing_5488_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5488

theorem excluded_5489 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5489.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5489 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5489_0 indexing_5489_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5489

theorem excluded_5490 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5490.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5490 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5490_0 indexing_5490_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5490

theorem excluded_5491 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5491.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5491 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5491_0 indexing_5491_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5491

theorem excluded_5492 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5492.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5492 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5492_0 indexing_5492_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5492

theorem excluded_5493 : RootExcluded 7 Erdos132.ElevenSpectrum.Root5493.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5493 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5493_0 indexing_5493_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5493

end Erdos132.FieldTables
