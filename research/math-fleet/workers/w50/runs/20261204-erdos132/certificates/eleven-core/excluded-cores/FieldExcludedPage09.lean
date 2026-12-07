import FieldRootExcluded
import FieldPhysicalPage09.lean

namespace Erdos132.FieldTables

theorem excluded_5434 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5434.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5434 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5434_0 indexing_5434_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5434

theorem excluded_5435 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5435.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5435 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5435_0 indexing_5435_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5435

theorem excluded_5436 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5436.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5436 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5436_0 indexing_5436_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5436

theorem excluded_5437 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5437.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5437 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5437_0 indexing_5437_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5437

theorem excluded_5438 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5438.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5438 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5438_0 indexing_5438_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5438

theorem excluded_5439 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5439.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5439 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5439_0 indexing_5439_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5439

theorem excluded_5440 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5440.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5440 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5440_0 indexing_5440_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5440

theorem excluded_5441 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5441.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5441 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5441_0 indexing_5441_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5441

end Erdos132.FieldTables
