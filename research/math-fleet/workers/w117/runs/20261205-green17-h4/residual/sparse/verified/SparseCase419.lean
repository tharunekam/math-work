import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube419 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, true), (229, false), (244, true), (221, true), (224, false), (227, false), (236, false), (242, false), (239, false), (254, true), (228, false), (231, true), (206, false), (212, false), (214, true), (202, true), (193, true), (176, true), (180, true), (118, false), (88, true), (110, false), (86, false), (78, false), (182, true), (175, false), (186, true), (147, true), (122, true)]

def rows419 : List Origin :=
  [.red 0 180, .red 2 176, .red 7 186, .red 9 211, .red 10 180, .red 10 233, .red 16 113, .red 16 159,
    .red 18 144, .red 18 176, .red 18 183, .red 19 162, .red 20 88, .red 20 161, .red 20 172, .red 21 158,
    .red 22 140, .red 23 207, .red 25 96, .red 25 130, .red 28 147, .red 29 122, .red 30 99, .red 31 122,
    .red 33 54, .red 33 88, .red 33 187, .red 34 144, .red 35 130, .red 35 144, .red 37 138, .red 37 155,
    .red 37 182, .red 38 143, .red 38 176, .red 39 174, .red 40 139, .red 41 130, .red 41 160, .red 43 170,
    .red 44 103, .red 44 141, .red 45 88, .red 45 90, .red 45 101, .red 45 122, .red 46 88, .red 48 88,
    .red 48 95, .red 48 133, .red 49 144, .red 50 142, .red 52 70, .red 52 149, .red 53 167, .red 54 70,
    .red 54 121, .red 54 144, .red 54 148, .red 55 146, .red 56 88, .red 57 64, .red 57 144, .red 58 140,
    .red 59 62, .red 60 132, .red 60 153, .red 61 120, .red 61 131, .red 62 88, .red 63 116, .red 64 128,
    .red 68 117, .red 70 51, .red 71 114, .red 72 129, .red 73 106, .red 74 105, .red 77 88, .red 77 102,
    .red 78 97, .red 81 94, .red 81 111, .red 82 88, .red 83 46, .red 86 70, .red 98 77, .red 109 38,
    .blue 0 128, .blue 1 142, .blue 2 96, .blue 3 97, .blue 3 151, .blue 7 46, .blue 10 95, .blue 12 38,
    .pair 19, .pair 31, .pair 56, .pair 63, .pair 66, .pair 75, .pair 84, .guard (271, false),
    .guard (275, true), .guard (258, true), .guard (249, false), .guard (255, true), .guard (244, true), .guard (221, true), .guard (227, false), .guard (254, true),
    .guard (231, true), .guard (214, true), .guard (202, true), .guard (193, true), .guard (176, true), .guard (180, true), .guard (118, false), .guard (88, true),
    .guard (110, false), .guard (86, false), .guard (78, false), .guard (182, true), .guard (175, false), .guard (186, true), .guard (147, true), .guard (122, true)]

def trace419 : List RUP.Step :=
  [([(144, false)], [116, 49, 118, 112, 77, 126, 108, 73, 106, 72, 110, 37, 114, 100, 15, 115, 11, 109, 51, 127, 117, 21, 30, 111, 97, 107, 63, 104, 95, 124, 120, 70, 113, 32, 8, 9, 105, 55, 84, 125, 28, 27, 5, 10, 58, 18, 101, 35, 93, 14]),
   ([(144, true), (130, false)], [128, 116, 109, 52, 115, 106, 60, 114, 100, 124, 22, 126, 24, 20, 118, 16, 39, 12, 110, 99, 29, 46, 40, 38, 112, 36, 90, 19, 80, 108, 78, 103, 105, 83, 75, 73, 68, 85, 120, 25, 65, 123, 122, 117, 82, 121, 119, 102, 43, 94, 53, 76, 66, 47, 31, 113, 42, 91, 81, 127, 45, 13, 7, 57, 56, 50, 48, 61, 54, 67, 86, 92, 23]),
   ([(144, true), (130, true)], [120, 114, 70, 116, 113, 32, 117, 8, 106, 72, 115, 105, 76, 108, 69, 112, 66, 124, 50, 118, 43, 47, 109, 52, 60, 100, 128, 22, 126, 24, 26, 16, 39, 12, 110, 99, 79, 46, 40, 15, 36, 90, 88, 74, 62, 87, 41, 71, 1, 3, 18, 33, 6, 98, 96, 44, 48, 31, 37, 42, 34, 89, 17, 55, 84, 125, 2, 11, 27, 5, 10, 64, 59, 4, 35, 93]),
   ([(144, true)], [130, 131]),
   ([], [129, 132])]

theorem origins419 : rows419.all (Origin.valid cube419) = true := by decide +kernel

theorem replay419 : RUP.replay (formula rows419).clauses trace419 = true := by decide +kernel

theorem excludes419 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube419) : False :=
  exclude rows419 cube419 trace419 origins419 replay419 f hs hc

#print axioms excludes419

end Green17Bridge.Sparse
