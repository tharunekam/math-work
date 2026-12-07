import FieldRootExcluded
import FieldPhysicalPage04.lean

namespace Erdos132.FieldTables

theorem excluded_5393 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5393.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5393 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5393_0 indexing_5393_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5393

theorem excluded_5394 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5394.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5394 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5394_0 indexing_5394_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5394

theorem excluded_5395 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5395.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5395 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5395_0 indexing_5395_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5395

theorem excluded_5396 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5396.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5396 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5396_0 indexing_5396_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5396

theorem excluded_5397 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5397.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5397 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5397_0 indexing_5397_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5397

theorem excluded_5398 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5398.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5398 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5398_0 indexing_5398_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5398

theorem excluded_5399 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5399.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5399 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5399_0 indexing_5399_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5399

theorem excluded_5400 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5400.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5400 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5400_0 indexing_5400_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5400

end Erdos132.FieldTables
