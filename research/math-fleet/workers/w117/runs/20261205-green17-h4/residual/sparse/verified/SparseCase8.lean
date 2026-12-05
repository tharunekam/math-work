import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube8 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, true), (229, false), (235, true), (216, false), (220, true), (177, false), (183, false), (189, true), (176, true), (157, true), (206, false), (211, true), (118, false), (96, false), (129, true), (172, false), (222, true), (160, true), (226, true), (178, true)]

def rows8 : List Origin :=
  [.red 1 176, .red 1 218, .red 1 220, .red 1 254, .red 2 154, .red 3 222, .red 5 214, .red 6 197,
    .red 7 160, .red 8 226, .red 10 189, .red 12 176, .red 12 209, .red 13 175, .red 14 205, .red 14 245,
    .red 15 157, .red 15 188, .red 15 203, .red 15 226, .red 16 186, .red 16 211, .red 16 241, .red 17 142,
    .red 18 138, .red 18 220, .red 20 203, .red 21 176, .red 21 189, .red 22 157, .red 22 174, .red 22 199,
    .red 23 187, .red 23 211, .red 24 153, .red 26 176, .red 27 129, .red 28 131, .red 28 150, .red 29 129,
    .red 29 148, .red 29 160, .red 29 215, .red 30 98, .red 30 129, .red 30 158, .red 30 189, .red 31 125,
    .red 31 146, .red 31 157, .red 31 171, .red 31 194, .red 32 145, .red 32 156, .red 32 160, .red 34 141,
    .red 35 186, .red 36 152, .red 36 160, .red 37 150, .red 37 159, .red 37 182, .red 38 157, .red 39 195,
    .red 40 129, .red 41 161, .red 43 132, .red 43 134, .red 43 157, .red 45 130, .red 45 143, .red 46 164,
    .red 49 110, .red 49 126, .red 50 109, .red 54 165, .red 56 140, .red 58 117, .red 60 136, .red 63 147,
    .red 64 124, .red 68 88, .red 68 120, .red 71 131, .red 75 102, .red 81 46, .red 85 103, .red 96 32,
    .red 96 60, .red 103 46, .blue 0 190, .blue 1 124, .blue 2 138, .blue 2 182, .blue 4 194, .blue 5 120,
    .blue 6 96, .blue 8 125, .blue 10 98, .blue 13 32, .pair 25, .pair 28, .pair 32, .pair 42,
    .pair 50, .pair 51, .pair 55, .pair 57, .pair 58, .pair 66, .pair 80, .pair 101,
    .guard (263, false), .guard (264, false), .guard (269, false), .guard (274, false), .guard (275, true), .guard (258, true), .guard (245, true), .guard (229, false),
    .guard (235, true), .guard (216, false), .guard (220, true), .guard (177, false), .guard (183, false), .guard (189, true), .guard (176, true), .guard (157, true),
    .guard (206, false), .guard (211, true), .guard (96, false), .guard (129, true), .guard (172, false), .guard (222, true), .guard (160, true), .guard (226, true),
    .guard (178, true)]

def trace8 : List RUP.Step :=
  [([(197, false)], [126, 136, 118, 52, 134, 119, 32, 130, 8, 121, 13, 123, 7, 135, 109, 3, 120, 59, 26, 10, 102, 34, 114, 115, 116, 95, 81, 127, 74, 132, 88, 128, 89, 112, 82, 137, 85, 111, 70, 110, 46, 133, 57, 11, 22, 20, 4, 100, 83, 67, 25, 90, 54, 108, 9, 31, 1, 104, 28, 122, 96, 86, 68, 79, 77, 24, 49, 58, 5, 92, 131, 117, 87, 73, 78, 38, 53, 61, 107, 17, 33, 69, 97, 41]),
   ([(197, true), (203, false)], [128, 126, 48, 137, 134, 68, 121, 71, 136, 58, 119, 66, 132, 130, 65, 127, 25, 56, 110, 117, 80, 35, 54, 40, 123, 108, 76, 135, 9, 51, 106, 124, 30, 125, 21, 93, 44, 75, 118, 83, 84, 24, 72, 14, 19, 36, 23, 101, 113, 116, 99, 39, 60, 129, 43, 27, 29, 20, 47, 16, 115, 98]),
   ([(197, true), (203, true)], [123, 118, 62, 132, 128, 37, 135, 45, 136, 52, 126, 130, 11, 129, 134, 121, 13, 119, 103, 117, 43, 2, 50, 3, 127, 105, 6, 94, 42, 104, 55, 64, 63, 28, 32, 69, 12, 15, 91, 18]),
   ([(197, true)], [139, 140]),
   ([], [138, 141])]

theorem origins8 : rows8.all (Origin.valid cube8) = true := by decide +kernel

theorem replay8 : RUP.replay (formula rows8).clauses trace8 = true := by decide +kernel

theorem excludes8 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube8) : False :=
  exclude rows8 cube8 trace8 origins8 replay8 f hs hc

#print axioms excludes8

end Green17Bridge.Sparse
