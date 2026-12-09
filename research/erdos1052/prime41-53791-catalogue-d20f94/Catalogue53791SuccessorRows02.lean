import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock02 : List SuccessorRow := [
  ⟨88757287, 3, 0, [3301, 3361]⟩,
  ⟨88783531, 2, 1, [541363]⟩,
  ⟨90424351, 5, 4, []⟩,
  ⟨108161023, 11, 0, [52813]⟩,
  ⟨108163063, 3, 0, [13520383]⟩,
  ⟨138589183, 10, 1, [3301]⟩,
  ⟨141108223, 10, 1, [3361]⟩,
  ⟨141146107, 2, 1, [860647]⟩,
  ⟨177507853, 1, 0, [3361, 26407]⟩,
  ⟨180845341, 1, 2, [53791]⟩,
  ⟨343890451, 2, 1, [2096893]⟩,
  ⟨355029151, 5, 0, [3301, 3361]⟩,
  ⟨440532991, 17, 0, [3361]⟩,
  ⟨440655871, 13, 0, [53791]⟩,
  ⟨536866807, 3, 0, [67108351]⟩,
  ⟨560717383, 3, 0, [1303, 53791]⟩]

theorem rowBlock02_valid : rowBlock02.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
