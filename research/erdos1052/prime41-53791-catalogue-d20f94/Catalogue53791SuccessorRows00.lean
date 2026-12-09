import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock00 : List SuccessorRow := [
  ⟨26407, 3, 0, [3301]⟩,
  ⟨41983, 10, 1, []⟩,
  ⟨52813, 1, 0, [26407]⟩,
  ⟨53791, 5, 2, []⟩,
  ⟨107581, 1, 0, [53791]⟩,
  ⟨131071, 17, 0, []⟩,
  ⟨166783, 7, 0, [1303]⟩,
  ⟨215161, 1, 0, [107581]⟩,
  ⟨262111, 5, 0, [8191]⟩,
  ⟨524221, 1, 0, [262111]⟩,
  ⟨524287, 19, 0, []⟩,
  ⟨541363, 2, 1, [3301]⟩,
  ⟨671743, 14, 1, []⟩,
  ⟨860647, 3, 0, [107581]⟩,
  ⟨1048447, 7, 0, [8191]⟩,
  ⟨1048573, 1, 0, [524287]⟩]

theorem rowBlock00_valid : rowBlock00.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
