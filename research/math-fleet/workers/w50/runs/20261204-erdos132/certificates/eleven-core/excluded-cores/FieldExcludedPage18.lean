import FieldRootExcluded
import FieldPhysicalPage18.lean

namespace Erdos132.FieldTables

theorem excluded_5510 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5510.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5510 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5510_0 indexing_5510_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5510

theorem excluded_5511 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5511.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5511 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5511_0 indexing_5511_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5511

theorem excluded_5512 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5512.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5512 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5512_0 indexing_5512_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5512

theorem excluded_5513 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5513.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5513 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5513_0 indexing_5513_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5513

theorem excluded_5514 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5514.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5514 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5514_0 indexing_5514_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5514

theorem excluded_5515 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5515.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5515 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5515_0 indexing_5515_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5515

theorem excluded_5516 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5516.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5516 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5516_0 indexing_5516_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5516

theorem excluded_5517 : RootExcluded 8 Erdos132.ElevenSpectrum.Root5517.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5517 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5517_0 indexing_5517_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5517

end Erdos132.FieldTables
