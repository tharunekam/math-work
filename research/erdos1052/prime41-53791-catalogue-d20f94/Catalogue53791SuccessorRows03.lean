import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock03 : List SuccessorRow := [
  ⟨564582463, 6, 1, [215161]⟩,
  ⟨718218811, 2, 1, [1303, 3361]⟩,
  ⟨881220511, 5, 0, [27538141]⟩,
  ⟨1073733343, 5, 0, [33554167]⟩,
  ⟨1375555903, 6, 1, [524221]⟩,
  ⟨1420485343, 5, 2, [26407]⟩,
  ⟨1730576383, 15, 0, [52813]⟩,
  ⟨1750562257, 1, 0, [1303, 671743]⟩,
  ⟨1762131967, 19, 0, [3361]⟩,
  ⟨1762391941, 1, 0, [8191, 107581]⟩,
  ⟨1762431001, 1, 2, [524221]⟩,
  ⟨1762653631, 6, 1, [671743]⟩,
  ⟨2147205121, 1, 0, [8191, 131071]⟩,
  ⟨2147477503, 11, 0, [1048573]⟩,
  ⟨2147483647, 31, 0, []⟩,
  ⟨2217342943, 5, 0, [69291967]⟩]

theorem rowBlock03_valid : rowBlock03.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
