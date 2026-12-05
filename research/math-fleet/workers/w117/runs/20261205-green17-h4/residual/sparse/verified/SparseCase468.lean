import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube468 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, false), (259, true), (213, false), (221, false), (217, false), (225, false), (229, false), (233, true), (244, false), (242, true), (205, false), (211, true), (190, false), (195, false), (200, false), (210, false), (220, false), (215, true), (177, false), (183, true), (216, false), (228, false), (234, false), (252, false), (231, true), (196, false), (192, false), (212, true), (178, true), (157, true)]

def rows468 : List Origin :=
  [.red 1 181, .red 2 212, .red 4 173, .red 14 212, .red 15 183, .red 15 226, .red 16 181, .red 17 197,
    .red 18 193, .red 20 136, .red 20 233, .red 21 189, .red 21 214, .red 23 185, .red 23 211, .red 24 208,
    .red 25 207, .red 26 158, .red 28 154, .red 28 157, .red 29 155, .red 29 182, .red 31 151, .red 32 145,
    .red 32 209, .red 36 157, .red 41 127, .red 41 191, .red 42 172, .red 43 187, .red 46 164, .red 46 165,
    .red 47 137, .red 47 163, .red 51 127, .red 52 130, .red 54 123, .red 56 128, .red 73 127, .blue 0 184,
    .blue 3 165, .blue 6 123, .blue 8 118, .blue 8 127, .blue 8 128, .pair 44, .pair 46, .pair 65,
    .pair 66, .pair 79, .guard (262, false), .guard (263, false), .guard (271, false), .guard (272, false), .guard (275, true), .guard (258, true),
    .guard (245, false), .guard (253, false), .guard (259, true), .guard (213, false), .guard (221, false), .guard (217, false), .guard (225, false), .guard (229, false),
    .guard (233, true), .guard (244, false), .guard (242, true), .guard (205, false), .guard (211, true), .guard (190, false), .guard (195, false), .guard (200, false),
    .guard (215, true), .guard (177, false), .guard (183, true), .guard (228, false), .guard (231, true), .guard (196, false), .guard (192, false), .guard (212, true),
    .guard (178, true), .guard (157, true)]

def trace468 : List RUP.Step :=
  [([(185, false)], [81, 65, 37, 75, 67, 38, 33, 80, 48, 73, 21, 69, 56, 31, 3, 22, 55, 28, 72, 14, 2, 4, 57, 11, 52, 54, 45, 36, 49, 23, 18, 59, 32, 29, 82, 10, 24, 19, 34, 1, 70, 5, 16, 62, 6, 15, 66, 58, 51, 53, 44, 77, 35, 20, 9, 17, 13, 61, 76, 42]),
   ([(185, true)], [80, 59, 32, 77, 47, 82, 73, 20, 55, 30, 65, 46, 69, 12, 70, 28, 79, 9, 26, 71, 78, 8, 75, 5, 72, 40, 50, 81, 10, 24, 19, 34, 56, 29, 7, 16, 62, 67, 6, 15, 66, 58, 51, 43, 27, 3, 74, 39, 68, 25, 60, 61, 63, 64, 41]),
   ([], [83, 84])]

theorem origins468 : rows468.all (Origin.valid cube468) = true := by decide +kernel

theorem replay468 : RUP.replay (formula rows468).clauses trace468 = true := by decide +kernel

theorem excludes468 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube468) : False :=
  exclude rows468 cube468 trace468 origins468 replay468 f hs hc

#print axioms excludes468

end Green17Bridge.Sparse
