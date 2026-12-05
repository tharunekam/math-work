import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube125 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, true), (229, false), (232, false), (235, false), (244, false), (247, false), (250, false), (256, true), (205, false), (202, false), (217, false), (214, true), (221, false), (213, false), (225, true), (197, true), (181, false), (187, true), (226, false), (227, true), (171, false), (186, false), (191, false), (216, true), (168, false), (165, false), (166, false), (173, true), (222, false), (248, true)]

def rows125 : List Origin :=
  [.red 0 143, .red 0 182, .red 1 141, .red 1 193, .red 1 214, .red 1 223, .red 1 254, .red 1 256,
    .red 4 177, .red 5 227, .red 6 183, .red 6 190, .red 7 112, .red 8 188, .red 9 173, .red 9 177,
    .red 10 182, .red 12 156, .red 12 201, .red 12 214, .red 13 159, .red 13 169, .red 14 97, .red 14 167,
    .red 14 182, .red 14 228, .red 15 182, .red 16 156, .red 16 180, .red 16 182, .red 16 193, .red 16 197,
    .red 17 207, .red 18 178, .red 18 237, .red 19 142, .red 21 112, .red 23 227, .red 25 130, .red 25 162,
    .red 25 164, .red 26 129, .red 26 160, .red 26 173, .red 26 189, .red 27 117, .red 27 187, .red 28 158,
    .red 28 190, .red 28 198, .red 30 81, .red 30 112, .red 30 125, .red 30 142, .red 30 152, .red 30 156,
    .red 30 194, .red 30 196, .red 31 184, .red 31 211, .red 32 79, .red 32 129, .red 32 192, .red 33 148,
    .red 35 161, .red 36 182, .red 37 97, .red 37 107, .red 37 149, .red 37 182, .red 39 147, .red 40 132,
    .red 40 173, .red 41 141, .red 41 172, .red 41 174, .red 42 97, .red 42 130, .red 42 139, .red 43 99,
    .red 43 170, .red 44 97, .red 44 137, .red 45 141, .red 45 151, .red 45 164, .red 47 162, .red 49 133,
    .red 49 156, .red 49 175, .red 50 112, .red 50 146, .red 50 156, .red 51 93, .red 51 112, .red 51 135,
    .red 51 152, .red 53 143, .red 55 131, .red 58 138, .red 58 157, .red 60 51, .red 60 121, .red 60 126,
    .red 60 136, .red 60 153, .red 63 97, .red 64 97, .red 64 145, .red 65 107, .red 69 103, .red 70 72,
    .red 71 112, .red 72 110, .red 72 112, .red 73 108, .red 74 37, .red 74 108, .red 77 119, .red 79 65,
    .red 81 63, .red 82 90, .red 101 54, .red 118 37, .blue 0 125, .blue 0 156, .blue 1 154, .blue 1 166,
    .blue 2 136, .blue 2 159, .blue 2 165, .blue 3 138, .blue 3 146, .blue 4 116, .blue 6 142, .blue 7 143,
    .blue 8 54, .blue 8 103, .blue 8 129, .blue 9 110, .blue 10 86, .blue 13 37, .pair 19, .pair 31,
    .pair 47, .pair 50, .pair 61, .pair 63, .pair 67, .pair 80, .pair 82, .pair 95,
    .guard (261, false), .guard (262, false), .guard (263, false), .guard (264, false), .guard (270, false), .guard (271, false), .guard (273, false), .guard (275, true),
    .guard (258, true), .guard (243, true), .guard (229, false), .guard (247, false), .guard (250, false), .guard (256, true), .guard (205, false), .guard (202, false),
    .guard (214, true), .guard (213, false), .guard (225, true), .guard (197, true), .guard (181, false), .guard (187, true), .guard (226, false), .guard (227, true),
    .guard (171, false), .guard (186, false), .guard (191, false), .guard (216, true), .guard (168, false), .guard (165, false), .guard (166, false), .guard (173, true),
    .guard (248, true)]

def trace125 : List RUP.Step :=
  [([(182, false), (112, false), (142, false)], [152, 174, 82, 166, 116, 172, 160, 119, 184, 180, 78, 21, 36, 182, 181, 177, 161, 76, 9, 169, 29, 178, 162, 45, 171, 63, 151, 27, 176, 19, 54, 33, 130, 74, 55, 91, 115, 58, 5, 163, 20, 38, 154, 141]),
   ([(182, false), (112, false), (142, true), (183, false)], [180, 160, 101, 174, 48, 184, 21, 169, 43, 152, 161, 118, 172, 119, 78, 171, 74, 55, 91, 76, 115, 176, 58, 162, 33, 5, 163, 20, 38, 154, 141, 107, 108, 95, 182, 183, 24, 181, 22, 81, 177, 166, 75, 126, 53, 185, 104, 23, 114, 77, 148, 29, 11, 44, 105, 79, 64, 85, 147, 90, 34, 173, 2, 129, 109, 70, 145, 165, 8, 157, 140, 13, 42, 99, 72, 117, 102, 120, 61, 94, 68, 103, 67, 69, 9, 179, 167, 66, 164, 153, 142, 88, 37, 83, 100, 125]),
   ([(182, false), (112, false), (142, true), (183, true), (156, false), (143, false)], [161, 123, 172, 105, 171, 79, 180, 64, 162, 85, 147, 160, 101, 174, 169, 43, 91, 183, 18, 166, 75, 90, 34, 173, 113, 129, 176, 121, 112, 51, 184, 122, 80, 116, 46, 185, 104, 152, 119, 39, 3, 182, 181, 177, 52, 9, 29, 178, 45, 63, 151, 27, 19, 93, 109, 170, 131, 97, 115, 58, 56, 163, 20, 98, 154, 141, 67, 1, 106, 108, 137]),
   ([(182, false), (112, false), (142, true), (183, true), (156, false), (143, true)], [160, 124, 184, 102, 172, 161, 105, 171, 79, 180, 64, 162, 85, 147, 101, 174, 169, 43, 91, 183, 18, 166, 75, 90, 34, 173, 113, 129, 120, 61, 94, 21, 24, 179, 30, 93, 47, 176, 6, 32, 164, 73, 155, 158, 136, 110, 103, 96, 69, 9, 167, 66, 10, 153, 142]),
   ([(182, false), (112, false), (142, true), (183, true), (156, false)], [188, 189]),
   ([(182, false), (112, false), (142, true), (183, true), (156, true)], [172, 150, 162, 103, 174, 185, 104, 99, 161, 105, 171, 69, 169, 91, 81, 9, 166, 113, 179, 27, 167, 25, 66, 175, 176, 20, 164, 7, 135, 84, 92, 85, 65, 183, 177, 146, 173, 178, 58, 134]),
   ([(182, false), (112, false), (142, true), (183, true)], [190, 191]),
   ([(182, false), (112, false), (142, true)], [187, 192]),
   ([(182, false), (112, false)], [186, 193]),
   ([(182, false), (112, true)], [182, 181, 177, 180, 161, 76, 174, 9, 172, 169, 29, 184, 162, 111, 103, 78, 171, 79, 64, 160, 101, 183, 90, 185, 59, 168, 60, 70, 163, 143, 164, 138, 15, 178, 45, 63, 4, 27, 176, 19, 17, 33, 31, 170, 131]),
   ([(182, false)], [194, 195]),
   ([(182, true), (188, false), (156, false)], [172, 166, 100, 185, 92, 169, 148, 180, 147, 174, 48, 40, 183, 161, 81, 76, 34, 178, 184, 28, 171, 57, 176, 50, 168, 132, 89, 133, 149]),
   ([(182, true), (188, false), (156, true)], [172, 185, 92, 169, 148, 180, 147, 174, 48, 40, 183, 161, 81, 76, 34, 178, 43, 181, 166, 75, 176, 146, 29, 59, 127, 41, 171, 57, 50, 168, 14, 86, 133]),
   ([(182, true), (188, false)], [197, 198]),
   ([(182, true), (188, true)], [172, 166, 100, 174, 176, 71, 184, 183, 181, 169, 161, 81, 75, 180, 76, 146, 34, 29, 185, 59, 178, 171, 63, 57, 58, 50, 128, 28, 182, 11, 19, 147, 48, 43, 41, 127, 87, 49, 162, 26, 160, 35, 144, 73, 156, 159, 139, 177, 16, 45, 12, 33, 170, 131, 62]),
   ([(182, true)], [199, 200]),
   ([], [196, 201])]

theorem origins125 : rows125.all (Origin.valid cube125) = true := by decide +kernel

theorem replay125 : RUP.replay (formula rows125).clauses trace125 = true := by decide +kernel

theorem excludes125 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube125) : False :=
  exclude rows125 cube125 trace125 origins125 replay125 f hs hc

#print axioms excludes125

end Green17Bridge.Sparse
