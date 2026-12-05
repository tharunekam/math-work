import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube164 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, false), (242, true), (212, true), (155, false), (137, false), (173, true), (119, true), (122, false), (140, false), (131, true), (98, false), (86, true), (116, true), (35, false), (29, false), (83, false), (23, true), (62, false), (44, false), (38, true), (147, true), (207, true)]

def rows164 : List Origin :=
  [.red 1 221, .red 3 181, .red 3 217, .red 3 221, .red 4 202, .red 4 207, .red 4 237, .red 4 242,
    .red 5 173, .red 6 207, .red 7 131, .red 9 222, .red 10 185, .red 10 236, .red 11 161, .red 12 131,
    .red 12 147, .red 12 199, .red 12 205, .red 12 221, .red 13 116, .red 13 193, .red 13 204, .red 14 101,
    .red 14 212, .red 15 131, .red 15 226, .red 16 173, .red 16 208, .red 16 225, .red 16 241, .red 17 185,
    .red 19 165, .red 19 185, .red 20 200, .red 21 181, .red 21 185, .red 22 198, .red 22 212, .red 24 94,
    .red 24 131, .red 25 121, .red 25 147, .red 25 181, .red 26 158, .red 26 185, .red 26 205, .red 26 221,
    .red 27 119, .red 27 219, .red 29 182, .red 30 85, .red 30 150, .red 31 157, .red 32 119, .red 32 181,
    .red 32 209, .red 33 86, .red 34 205, .red 36 168, .red 36 173, .red 36 184, .red 37 131, .red 37 147,
    .red 38 134, .red 40 116, .red 41 131, .red 42 119, .red 44 131, .red 44 157, .red 44 185, .red 45 166,
    .red 46 181, .red 49 131, .red 49 175, .red 50 103, .red 50 119, .red 50 130, .red 50 156, .red 51 116,
    .red 51 121, .red 53 167, .red 56 59, .red 56 90, .red 56 111, .red 56 128, .red 57 96, .red 57 116,
    .red 58 86, .red 58 157, .red 60 86, .red 61 123, .red 63 147, .red 64 38, .red 68 104, .red 68 116,
    .red 70 116, .red 72 86, .red 72 112, .red 73 94, .red 76 67, .red 77 38, .red 82 76, .red 84 72,
    .red 84 88, .red 85 86, .red 100 23, .red 108 38, .red 109 38, .blue 0 155, .blue 0 223, .blue 2 154,
    .blue 2 157, .blue 2 160, .blue 2 184, .blue 3 158, .blue 3 166, .blue 4 159, .blue 6 161, .blue 7 88,
    .blue 7 128, .blue 8 67, .blue 8 85, .blue 10 90, .blue 12 59, .pair 19, .pair 22, .pair 30,
    .pair 35, .pair 45, .pair 56, .pair 70, .guard (266, false), .guard (267, false), .guard (273, false), .guard (275, true),
    .guard (258, true), .guard (245, false), .guard (247, true), .guard (221, true), .guard (178, false), .guard (171, false), .guard (192, false), .guard (185, true),
    .guard (224, false), .guard (242, true), .guard (212, true), .guard (155, false), .guard (137, false), .guard (173, true), .guard (119, true), .guard (131, true),
    .guard (98, false), .guard (86, true), .guard (116, true), .guard (23, true), .guard (38, true), .guard (147, true), .guard (207, true)]

def trace164 : List RUP.Step :=
  [([(181, false), (225, false)], [155, 158, 52, 150, 144, 15, 136, 75, 147, 146, 51, 2, 159, 13, 36, 139, 61, 140, 3, 145, 152, 74, 137, 126, 138, 8, 30, 133, 135, 119, 100, 157, 94, 99, 81, 62, 97, 28, 22, 18, 5, 34, 29, 93, 56, 80, 1, 27, 4, 115, 78, 11, 109, 83, 153, 85, 156, 107, 149, 53, 26, 69, 67, 73, 31, 96, 134, 125, 104, 72, 123]),
   ([(181, false), (225, true)], [147, 137, 72, 151, 140, 77, 155, 158, 144, 64, 145, 146, 27, 25, 136, 73, 159, 37, 71, 152, 74, 44, 139, 20, 39, 14, 7, 126, 46, 111, 88, 141, 51, 130, 150, 28, 157, 102, 5, 129, 61, 56, 154, 98, 131, 63, 9, 62, 2, 43, 57, 50, 118, 23, 12, 117, 84, 24, 99, 92, 65, 89, 41, 82, 35, 93, 127, 133, 124, 38]),
   ([(181, false)], [160, 161]),
   ([(181, true), (157, false)], [158, 150, 17, 152, 26, 147, 137, 72, 159, 63, 154, 106, 151, 49, 141, 140, 62, 155, 97, 28, 22, 144, 13, 43, 139, 70, 91, 114, 45, 68, 77, 146, 86, 132, 16, 55, 60, 69, 143, 35, 136, 90, 145, 59, 48, 157, 108, 121, 88, 51, 130, 102, 66, 129, 61, 10, 12, 116, 15, 54, 32, 6, 126, 138, 8, 47, 133, 135, 119, 19]),
   ([(181, true), (157, true)], [150, 137, 105, 158, 17, 152, 26, 147, 72, 159, 63, 154, 106, 151, 49, 141, 140, 62, 155, 97, 28, 22, 144, 13, 43, 5, 112, 87, 146, 95, 99, 58, 86, 132, 55, 113, 60, 69, 143, 35, 91, 139, 128, 120, 101, 148, 79, 45, 15, 68, 131, 33, 136, 82, 77, 142, 110, 103, 52, 40, 76, 42, 21, 11, 157, 109, 93, 122]),
   ([(181, true)], [163, 164]),
   ([], [162, 165])]

theorem origins164 : rows164.all (Origin.valid cube164) = true := by decide +kernel

theorem replay164 : RUP.replay (formula rows164).clauses trace164 = true := by decide +kernel

theorem excludes164 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube164) : False :=
  exclude rows164 cube164 trace164 origins164 replay164 f hs hc

#print axioms excludes164

end Green17Bridge.Sparse
