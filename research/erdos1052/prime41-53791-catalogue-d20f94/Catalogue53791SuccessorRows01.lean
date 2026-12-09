import Catalogue53791SuccessorRow

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

noncomputable def rowBlock01 : List SuccessorRow := [
  ⟨2096893, 1, 0, [1048447]⟩,
  ⟨4194271, 5, 0, [131071]⟩,
  ⟨10747903, 18, 1, []⟩,
  ⟨13520383, 9, 0, [26407]⟩,
  ⟨13676287, 8, 1, [1303]⟩,
  ⟨13770751, 13, 2, []⟩,
  ⟨16777183, 5, 0, [524287]⟩,
  ⟨27538141, 1, 2, [8191]⟩,
  ⟨27540607, 7, 0, [215161]⟩,
  ⟨27540847, 4, 1, [41983]⟩,
  ⟨27540991, 9, 0, [53791]⟩,
  ⟨33554167, 3, 0, [4194271]⟩,
  ⟨55081981, 1, 0, [27540991]⟩,
  ⟨67108351, 9, 0, [131071]⟩,
  ⟨69291967, 6, 1, [26407]⟩,
  ⟨85983067, 2, 1, [524287]⟩]

theorem rowBlock01_valid : rowBlock01.all (validB candidates) = true := by decide +kernel

end Erdos1052.Catalogue53791.WitnessData
