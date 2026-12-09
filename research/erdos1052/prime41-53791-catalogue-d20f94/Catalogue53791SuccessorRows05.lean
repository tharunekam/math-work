import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock05 : List SuccessorRow := [
  ⟨4516659547, 2, 1, [27540607]⟩,
  ⟨5502883387, 2, 1, [33554167]⟩,
  ⟨5681991493, 1, 0, [3301, 860647]⟩,
  ⟨5682146047, 8, 1, [541363]⟩,
  ⟨5785329631, 5, 0, [3361, 53791]⟩,
  ⟨7047660733, 1, 0, [3361, 1048447]⟩,
  ⟨7050395647, 15, 0, [215161]⟩,
  ⟨7050457087, 12, 1, [41983]⟩,
  ⟨7414796863, 6, 5, []⟩,
  ⟨8588877823, 13, 0, [1048447]⟩,
  ⟨8971478143, 7, 0, [1303, 53791]⟩,
  ⟨11004499711, 8, 1, [1048447]⟩,
  ⟨11005766773, 1, 0, [5502883387]⟩,
  ⟨11005767103, 6, 1, [4194271]⟩,
  ⟨11005769563, 2, 1, [67108351]⟩,
  ⟨11286356671, 6, 1, [1303, 3301]⟩]

theorem rowBlock05_valid : rowBlock05.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
