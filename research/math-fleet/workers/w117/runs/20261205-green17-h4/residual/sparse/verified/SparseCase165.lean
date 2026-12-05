import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube165 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, false), (242, true), (212, true), (155, false), (137, false), (173, true), (119, true), (122, false), (140, false), (131, true), (98, false), (86, true), (116, true), (35, false), (29, false), (83, false), (23, true), (62, false), (44, false), (38, true), (147, true), (207, false), (191, true), (75, true)]

def rows165 : List Origin :=
  [.red 0 85, .red 2 113, .red 4 242, .red 6 79, .red 7 131, .red 8 75, .red 10 94, .red 10 151,
    .red 10 174, .red 11 107, .red 11 161, .red 12 105, .red 13 86, .red 13 119, .red 14 75, .red 14 101,
    .red 15 87, .red 15 115, .red 15 131, .red 15 226, .red 17 57, .red 18 23, .red 18 67, .red 18 100,
    .red 20 200, .red 21 75, .red 21 87, .red 21 147, .red 22 70, .red 25 23, .red 25 67, .red 25 79,
    .red 25 93, .red 25 121, .red 26 185, .red 27 91, .red 28 87, .red 29 56, .red 29 182, .red 30 85,
    .red 31 87, .red 34 61, .red 34 151, .red 35 75, .red 36 173, .red 37 55, .red 37 109, .red 39 93,
    .red 39 105, .red 40 75, .red 41 89, .red 43 31, .red 43 87, .red 43 103, .red 44 61, .red 45 93,
    .red 50 100, .red 50 119, .red 51 23, .red 54 38, .red 54 75, .red 64 61, .red 64 82, .red 66 124,
    .red 70 116, .red 72 112, .red 73 73, .red 73 99, .red 77 38, .red 84 88, .red 89 95, .red 92 61,
    .red 93 87, .red 95 55, .red 106 61, .red 111 23, .blue 1 83, .blue 2 79, .blue 5 49, .blue 5 67,
    .blue 5 85, .blue 7 82, .blue 12 31, .blue 13 42, .pair 19, .pair 65, .guard (266, false), .guard (275, true),
    .guard (258, true), .guard (247, true), .guard (213, false), .guard (221, true), .guard (178, false), .guard (185, true), .guard (224, false), .guard (242, true),
    .guard (212, true), .guard (173, true), .guard (119, true), .guard (122, false), .guard (140, false), .guard (131, true), .guard (98, false), .guard (86, true),
    .guard (116, true), .guard (83, false), .guard (23, true), .guard (44, false), .guard (38, true), .guard (147, true), .guard (191, true), .guard (75, true)]

def trace165 : List RUP.Step :=
  [([(87, false)], [104, 1, 99, 110, 36, 112, 26, 17, 102, 27, 18, 98, 34, 107, 59, 14, 5, 105, 37, 41, 50, 19, 111, 28, 53, 88, 73, 81]),
   ([(87, true), (93, false)], [112, 99, 52, 108, 21, 105, 29, 106, 107, 30, 102, 46, 31, 110, 92, 67, 104, 4, 40, 36, 26, 111, 54, 94, 47, 18, 98, 34, 59, 48, 56, 33, 79, 42, 100, 90, 76, 109, 60, 11, 89, 65, 96, 25, 91, 20, 97, 35, 83, 22, 38, 6, 103, 66, 62, 101, 72, 88, 75, 39, 45, 95, 85, 3, 87, 84, 9]),
   ([(87, true), (93, true)], [110, 97, 63, 112, 106, 105, 40, 102, 98, 51, 99, 36, 94, 88, 71, 26, 90, 68, 16, 111, 54, 10, 47, 44, 2, 18, 77, 15, 103, 107, 30, 104, 23, 92, 67, 32, 34, 59, 14, 5, 49, 50, 19, 80, 74, 79, 55, 89, 70, 7, 66, 12, 64, 78, 13, 100, 61, 24, 86, 72, 8, 58, 93, 43, 109, 69, 57, 45, 82]),
   ([(87, true)], [114, 115]),
   ([], [113, 116])]

theorem origins165 : rows165.all (Origin.valid cube165) = true := by decide +kernel

theorem replay165 : RUP.replay (formula rows165).clauses trace165 = true := by decide +kernel

theorem excludes165 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube165) : False :=
  exclude rows165 cube165 trace165 origins165 replay165 f hs hc

#print axioms excludes165

end Green17Bridge.Sparse
