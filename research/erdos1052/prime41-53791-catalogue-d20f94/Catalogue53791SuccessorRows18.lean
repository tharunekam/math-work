import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock18 : List SuccessorRow := [
  ⟨902478271231, 8, 1, [85983067]⟩,
  ⟨902479937503, 5, 0, [28202498047]⟩,
  ⟨925170935047, 3, 0, [1303, 3361, 26407]⟩,
  ⟨925205959687, 3, 0, [1303, 88757287]⟩,
  ⟨925428678871, 3, 2, [1303, 52813]⟩,
  ⟨942565922503, 3, 2, [1303, 53791]⟩,
  ⟨948794059483, 2, 1, [5785329631]⟩]

theorem rowBlock18_valid : rowBlock18.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
