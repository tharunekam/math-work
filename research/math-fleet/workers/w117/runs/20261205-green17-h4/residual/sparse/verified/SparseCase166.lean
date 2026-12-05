import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube166 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, false), (242, true), (212, true), (155, false), (137, false), (173, true), (119, true), (122, false), (140, false), (131, true), (98, false), (86, true), (116, true), (35, false), (29, false), (83, false), (23, true), (62, false), (44, false), (38, true), (147, true), (207, false), (191, true), (75, false), (43, true), (97, true), (162, true)]

def rows166 : List Origin :=
  [.red 2 147, .red 2 185, .red 4 237, .red 4 242, .red 5 173, .red 7 131, .red 7 196, .red 9 86,
    .red 11 150, .red 11 161, .red 12 106, .red 12 147, .red 12 221, .red 14 212, .red 15 131, .red 15 226,
    .red 20 200, .red 21 147, .red 25 147, .red 25 195, .red 26 43, .red 26 185, .red 27 119, .red 27 219,
    .red 30 131, .red 30 150, .red 31 86, .red 32 209, .red 36 116, .red 36 184, .red 37 109, .red 37 147,
    .red 37 153, .red 39 162, .red 40 106, .red 42 119, .red 44 185, .red 45 166, .red 47 125, .red 52 106,
    .red 53 167, .red 56 128, .red 57 131, .red 60 86, .red 60 153, .red 61 57, .red 63 119, .red 67 106,
    .red 70 116, .red 73 43, .red 75 97, .red 77 38, .red 85 86, .red 88 43, .red 89 95, .red 109 38,
    .red 111 23, .blue 2 160, .blue 4 159, .blue 6 118, .blue 6 125, .blue 10 95, .blue 12 44, .pair 17,
    .pair 19, .pair 30, .pair 56, .pair 65, .guard (271, false), .guard (275, true), .guard (258, true), .guard (247, true),
    .guard (213, false), .guard (221, true), .guard (178, false), .guard (185, true), .guard (224, false), .guard (242, true), .guard (212, true), .guard (173, true),
    .guard (119, true), .guard (122, false), .guard (131, true), .guard (86, true), .guard (116, true), .guard (83, false), .guard (23, true), .guard (44, false),
    .guard (38, true), .guard (147, true), .guard (191, true), .guard (43, true), .guard (97, true), .guard (162, true)]

def trace166 : List RUP.Step :=
  [([(106, false)], [90, 80, 12, 83, 15, 79, 71, 38, 91, 18, 84, 53, 81, 23, 75, 88, 92, 93, 21, 86, 8, 76, 31, 82, 87, 72, 57, 89, 56, 10, 78, 48, 85, 49, 74, 17, 73, 16, 22, 4, 63, 46, 30, 39, 11, 6, 68, 70, 41, 35, 20, 94, 34, 28, 66, 32, 37, 3, 61, 29, 25, 19, 36, 44, 58, 40, 67, 5, 43, 52, 45, 24, 77, 33, 13, 59, 7]),
   ([(106, true)], [84, 76, 70, 55, 92, 91, 50, 78, 42, 83, 90, 6, 80, 10, 71, 53, 81, 72, 47, 89, 85, 52, 94, 36, 66, 79, 14, 65, 93, 51, 64, 69, 62, 27, 74, 39, 54, 68, 1, 12, 41, 9, 26, 2, 20, 34, 28, 32, 37, 60]),
   ([], [95, 96])]

theorem origins166 : rows166.all (Origin.valid cube166) = true := by decide +kernel

theorem replay166 : RUP.replay (formula rows166).clauses trace166 = true := by decide +kernel

theorem excludes166 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube166) : False :=
  exclude rows166 cube166 trace166 origins166 replay166 f hs hc

#print axioms excludes166

end Green17Bridge.Sparse
