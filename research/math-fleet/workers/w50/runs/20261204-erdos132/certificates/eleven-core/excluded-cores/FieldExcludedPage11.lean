import FieldRootExcluded
import FieldPhysicalPage11.lean

namespace Erdos132.FieldTables

theorem excluded_5452 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5452.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5452 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5452_0 indexing_5452_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5452

theorem excluded_5454 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5454.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5454 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5454_0 indexing_5454_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5454_1 indexing_5454_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5454

theorem excluded_5455 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5455.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5455 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5455_0 indexing_5455_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5455

theorem excluded_5456 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5456.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5456 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5456_0 indexing_5456_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5456

theorem excluded_5457 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5457.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5457 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5457_0 indexing_5457_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5457

theorem excluded_5458 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5458.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5458 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5458_0 indexing_5458_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5458

end Erdos132.FieldTables
