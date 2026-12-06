import HistoricalMultiCore

namespace Green17Bridge.Historical.V11DepthTwoHelper
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Multipath := [
  ⟨[(161, true), (212, true), (210, false), (179, true), (233, true), (181, true), (195, true), (180, false), (227, true), (208, true), (202, false), (234, true), (230, false), (248, true), (136, true), (54, true)], [.red 8 161, .red 12 182, .red 13 184, .red 14 218, .red 16 161, .red 16 164, .red 18 195, .red 21 190, .red 24 136, .red 26 179, .red 32 161, .red 35 136, .red 35 162, .red 37 136, .red 39 168, .red 42 136, .red 44 136, .red 55 136, .blue 1 162, .blue 3 166, .pair 44, .pair 50, .pair 111, .guard (161, true), .guard (212, true), .guard (210, false), .guard (179, true), .guard (233, true), .guard (181, true), .guard (195, true), .guard (180, false), .guard (227, true), .guard (208, true), .guard (202, false), .guard (234, true), .guard (230, false), .guard (248, true), .guard (136, true), .guard (54, true)], [([(161, false), (212, false), (210, true), (179, false), (233, false), (181, false), (195, false), (180, true), (227, false), (208, false), (202, true), (234, false), (230, true), (248, false), (136, false), (54, false)], [1, 10, 21, 5, 7, 11, 22, 2, 8, 4, 15, 9, 12, 14, 16, 17, 18, 23, 20, 3, 6, 13, 19]), ([], [24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40])]⟩
]

theorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel
theorem replays : entries.all Multipath.replays = true := by decide +kernel
def guards := entries.map Multipath.guard
theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube := by
  exact exclude_multipath_group entries provenance replays
end Green17Bridge.Historical.V11DepthTwoHelper
#print axioms Green17Bridge.Historical.V11DepthTwoHelper.excludes
