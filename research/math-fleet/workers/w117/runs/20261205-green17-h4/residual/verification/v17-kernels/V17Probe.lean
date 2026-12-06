import HistoricalUnitCore

namespace Green17Bridge.Historical.V17Probe
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Three original-formula failed-literal refutations. These are helper cubes, not complete historical terminals. -/
def entries : List UnitCertificate := [
  ⟨[(208, true), (196, false), (188, false), (180, false), (211, true), (210, true), (189, true), (184, false), (174, false), (179, false), (259, true), (234, false), (224, false), (219, false), (214, false), (209, false), (194, false), (204, false), (230, true), (228, false), (247, true), (241, false), (238, false), (232, false), (229, false), (248, true), (261, true), (193, true)], [(208, true), (196, false), (188, false), (180, false), (211, true), (210, true), (189, true), (184, false), (174, false), (179, false), (259, true), (209, false), (194, false), (230, true), (247, true), (248, true), (261, true), (193, true)], [.red 0 210, .red 1 206, .red 10 189, .red 18 170, .red 20 168, .red 21 167, .red 48 161, .red 69 119, .red 18 192, .red 19 190, .red 21 186, .pair 47, .red 35 175, .red 36 173, .red 38 169, .red 57 131, .red 37 172, .red 52 155, .red 1 189, .red 3 185, .red 3 189, .red 14 178, .red 16 176, .red 67 125, .blue 1 168, .red 4 193, .red 31 166, .red 48 149, .red 60 137, .blue 2 161, .blue 2 167, .red 16 164, .red 21 171, .red 50 113, .blue 0 166, .blue 5 113, .red 33 143]⟩,
  ⟨[(255, true), (251, false), (243, false), (227, false), (215, false), (205, true), (211, false), (193, false), (187, false), (209, true), (204, false), (194, false), (199, false), (220, true), (219, false), (217, false), (237, true), (233, false), (231, false), (250, true), (247, false), (241, false), (238, false), (232, false), (229, false), (248, true), (261, true), (200, true)], [(251, false), (243, false), (227, false), (215, false), (205, true), (211, false), (187, false), (209, true), (199, false), (220, true), (219, false), (237, true), (231, false), (250, true), (247, false), (261, true), (200, true)], [.red 1 205, .red 14 205, .red 13 209, .red 16 203, .red 10 239, .red 4 195, .red 8 191, .blue 3 187]⟩,
  ⟨[(183, true), (159, false), (157, false), (56, true), (131, true), (116, false), (161, false), (77, true), (110, true), (101, false), (254, true), (227, false), (200, false), (191, false), (182, false), (173, false), (164, false), (155, false), (146, false), (119, false), (203, true), (170, true), (165, false), (229, true), (248, true), (261, true), (205, true)], [(183, true), (159, false), (157, false), (56, true), (131, true), (116, false), (161, false), (77, true), (110, true), (254, true), (200, false), (173, false), (164, false), (155, false), (203, true), (170, true), (165, false), (229, true), (248, true), (261, true), (205, true)], [.pair 110, .red 53 77, .red 20 110, .red 32 77, .red 9 183, .red 19 163, .red 62 77, .red 12 170, .red 32 137, .red 38 92, .red 41 170, .red 12 203, .red 24 204, .red 25 177, .red 48 131, .red 75 77, .red 44 158, .red 68 110, .red 31 197, .red 57 145, .red 91 77, .red 1 201, .red 23 181, .red 34 135, .red 36 131, .red 42 162, .red 48 156, .red 55 149, .red 63 77, .pair 72, .blue 3 137, .red 13 175, .red 18 151, .red 18 170, .red 28 131, .red 55 77, .red 64 124, .pair 88, .blue 1 149, .red 0 170, .red 16 171, .red 31 139, .blue 1 133, .red 28 147, .red 36 110, .blue 3 152, .red 20 150, .red 21 148, .red 27 192, .blue 0 149, .blue 7 92, .red 22 108]⟩
]

theorem provenance : entries.all UnitCertificate.validOrigins = true := by decide +kernel
theorem replays : entries.all UnitCertificate.validReplay = true := by decide +kernel

def guards : List (List (Literal Nat)) := entries.map UnitCertificate.guard

theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=
  excluded_of_checked_group entries provenance replays

end Green17Bridge.Historical.V17Probe

#print axioms Green17Bridge.Historical.V17Probe.excludes
