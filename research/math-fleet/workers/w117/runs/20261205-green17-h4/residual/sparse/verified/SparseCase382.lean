import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube382 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, true), (229, false), (232, false), (235, true), (240, false), (237, false), (244, false), (242, false), (248, false), (252, false), (250, true), (216, false), (224, true), (207, false), (210, false), (219, true), (172, false), (182, true), (201, false), (196, false), (211, true), (171, false), (185, false), (178, false), (199, false), (206, true), (135, false), (126, true), (189, false), (197, true)]

def rows382 : List Origin :=
  [.red 0 167, .red 0 168, .red 2 120, .red 3 211, .red 5 218, .red 6 168, .red 6 204, .red 10 197,
    .red 11 211, .red 12 156, .red 12 193, .red 13 169, .red 13 183, .red 13 205, .red 14 167, .red 14 220,
    .red 15 203, .red 17 182, .red 20 176, .red 21 206, .red 21 213, .red 22 123, .red 22 151, .red 22 212,
    .red 23 126, .red 23 158, .red 23 187, .red 25 148, .red 25 198, .red 26 157, .red 26 179, .red 27 141,
    .red 28 139, .red 28 153, .red 28 177, .red 30 188, .red 31 186, .red 32 169, .red 32 191, .red 33 190,
    .red 34 149, .red 35 146, .red 36 132, .red 36 145, .red 37 130, .red 37 148, .red 37 159, .red 37 181,
    .red 38 179, .red 38 180, .red 39 195, .red 40 168, .red 41 140, .red 42 125, .red 43 130, .red 43 162,
    .red 43 169, .red 44 168, .red 45 165, .red 46 164, .red 48 120, .red 48 126, .red 49 118, .red 50 117,
    .red 50 155, .red 50 173, .red 51 154, .red 52 129, .red 52 152, .red 55 163, .red 56 161, .red 58 115,
    .red 63 147, .blue 0 149, .blue 1 163, .blue 2 153, .blue 3 156, .blue 4 115, .blue 4 120, .blue 4 130,
    .blue 4 135, .blue 4 148, .blue 4 153, .blue 4 173, .blue 5 117, .blue 6 118, .blue 6 125, .pair 19,
    .pair 42, .pair 47, .pair 53, .pair 54, .pair 58, .pair 59, .guard (275, true), .guard (258, true),
    .guard (243, false), .guard (253, false), .guard (257, true), .guard (235, true), .guard (237, false), .guard (248, false), .guard (250, true), .guard (216, false),
    .guard (224, true), .guard (207, false), .guard (210, false), .guard (219, true), .guard (172, false), .guard (182, true), .guard (201, false), .guard (196, false),
    .guard (211, true), .guard (171, false), .guard (185, false), .guard (178, false), .guard (206, true), .guard (135, false), .guard (126, true), .guard (189, false),
    .guard (197, true)]

def trace382 : List RUP.Step :=
  [([(169, false), (218, false), (168, false)], [119, 61, 113, 54, 117, 45, 118, 110, 105, 53, 108, 44, 99, 65, 93, 59, 2, 6, 96, 50, 115, 40, 100, 95, 51, 18, 79, 63, 43, 121, 33, 42, 34, 1, 48, 103, 36, 38, 52, 104, 92, 5, 86, 25]),
   ([(169, false), (218, false), (168, true)], [110, 10, 108, 93, 113, 96, 60, 109, 121, 19, 50, 103, 36, 100, 89, 112, 18, 7, 8, 24, 104, 16, 77, 41, 119, 34, 47, 117, 56, 99, 59, 114, 35, 12, 37, 120, 95, 51, 105, 29, 111, 76, 25, 23, 67, 65, 30, 94, 71, 70, 74, 55, 118, 53, 44, 91, 62, 115, 40, 107, 80, 69]),
   ([(169, false), (218, false)], [122, 123]),
   ([(169, false), (218, true), (168, false)], [113, 54, 117, 43, 121, 33, 108, 64, 110, 100, 68, 118, 32, 95, 73, 34, 47, 99, 59, 114, 35, 12, 120, 51, 111, 106, 96, 58, 85, 22, 93, 1, 48, 103, 36, 38, 52, 104, 92, 90, 101, 87, 105, 66, 116, 11, 29, 17, 8, 20, 88, 97, 102, 98, 84, 72, 119, 3, 45, 53, 44, 25, 65, 2, 6, 50, 115, 40, 78]),
   ([(169, false), (218, true), (168, true)], [118, 110, 105, 53, 108, 44, 119, 113, 34, 10, 121, 100, 47, 117, 103, 56, 99, 59, 114, 35, 96, 50, 12, 26, 95, 70, 66, 116, 36, 11, 29, 17, 8, 57, 9, 20, 82, 46, 120, 89, 51, 111, 76, 25, 65, 93, 91, 62, 115, 40, 28, 83, 14, 107, 4, 81]),
   ([(169, false), (218, true)], [125, 126]),
   ([(169, false)], [124, 127]),
   ([(169, true)], [105, 95, 66, 116, 121, 113, 13, 108, 103, 36, 117, 11, 29, 100, 17, 8, 99, 21, 70, 59, 110, 15, 114, 119, 62, 35, 48, 115, 27, 120, 39, 51, 75, 49, 9, 20, 31, 96, 88, 97, 102, 98, 84]),
   ([], [128, 129])]

theorem origins382 : rows382.all (Origin.valid cube382) = true := by decide +kernel

theorem replay382 : RUP.replay (formula rows382).clauses trace382 = true := by decide +kernel

theorem excludes382 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube382) : False :=
  exclude rows382 cube382 trace382 origins382 replay382 f hs hc

#print axioms excludes382

end Green17Bridge.Sparse
