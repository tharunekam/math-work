import FieldRootExcluded
import FieldPhysicalPage07.lean

namespace Erdos132.FieldTables

theorem excluded_5418 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5418.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5418 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5418_0 indexing_5418_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5418

theorem excluded_5419 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5419.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5419 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5419_0 indexing_5419_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5419

theorem excluded_5421 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5421.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5421 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5421_0 indexing_5421_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5421

theorem excluded_5422 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5422.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5422 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  rcases core with core|core
  · exact context.exclude model_5422_0 indexing_5422_0 (by decide +kernel) (by decide +kernel) core
  · exact context.exclude model_5422_1 indexing_5422_1 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5422

theorem excluded_5423 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5423.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5423 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5423_0 indexing_5423_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5423

theorem excluded_5424 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5424.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5424 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5424_0 indexing_5424_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5424

theorem excluded_5425 : RootExcluded 6 Erdos132.ElevenSpectrum.Root5425.spectrum.word := by
  intro A x R context measured
  have core := Erdos132.FieldReparam.Gram.physical_5425 x (fun k => (R k.val)^2)
    context.square_injective context.square_positive measured
  exact context.exclude model_5425_0 indexing_5425_0 (by decide +kernel) (by decide +kernel) core
#print axioms excluded_5425

end Erdos132.FieldTables
