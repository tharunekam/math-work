import SparseCore

namespace Green17Bridge.Sparse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube126 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, true), (229, false), (232, false), (235, false), (244, false), (247, false), (250, false), (256, true), (205, false), (202, false), (217, false), (214, true), (221, false), (213, false), (225, true), (197, true), (181, false), (187, true), (226, false), (227, true), (171, false), (186, false), (191, false), (216, true), (168, false), (165, false), (166, false), (173, true), (222, false), (248, false), (242, true), (182, true)]

def rows126 : List Origin :=
  [.red 0 110, .red 0 142, .red 0 143, .red 1 141, .red 1 193, .red 1 214, .red 1 223, .red 1 254,
    .red 1 256, .red 5 227, .red 6 142, .red 8 164, .red 10 162, .red 10 173, .red 10 182, .red 10 203,
    .red 12 130, .red 12 201, .red 12 214, .red 12 230, .red 13 128, .red 13 129, .red 13 159, .red 14 197,
    .red 14 228, .red 15 124, .red 16 95, .red 16 109, .red 16 128, .red 16 139, .red 16 180, .red 16 197,
    .red 16 241, .red 18 124, .red 18 178, .red 19 142, .red 21 112, .red 21 214, .red 22 193, .red 22 197,
    .red 23 227, .red 25 162, .red 25 173, .red 25 190, .red 26 129, .red 26 160, .red 26 173, .red 26 189,
    .red 27 117, .red 27 169, .red 27 187, .red 28 82, .red 28 129, .red 28 156, .red 28 158, .red 28 198,
    .red 29 113, .red 29 167, .red 30 81, .red 30 142, .red 30 156, .red 30 194, .red 30 196, .red 31 124,
    .red 31 211, .red 32 79, .red 32 192, .red 32 209, .red 33 129, .red 33 148, .red 34 127, .red 35 142,
    .red 36 182, .red 37 97, .red 37 149, .red 40 115, .red 40 143, .red 40 173, .red 41 98, .red 41 120,
    .red 41 172, .red 41 174, .red 42 130, .red 42 139, .red 43 170, .red 44 97, .red 44 137, .red 44 152,
    .red 45 151, .red 46 94, .red 47 129, .red 47 162, .red 47 179, .red 48 129, .red 49 143, .red 49 156,
    .red 49 175, .red 50 112, .red 50 156, .red 51 93, .red 51 110, .red 51 121, .red 51 135, .red 52 76,
    .red 53 134, .red 54 129, .red 55 131, .red 56 142, .red 57 98, .red 58 138, .red 58 157, .red 59 122,
    .red 60 136, .red 60 153, .red 63 45, .red 65 107, .red 68 104, .red 68 118, .red 69 103, .red 70 40,
    .red 70 72, .red 70 85, .red 70 133, .red 72 36, .red 73 108, .red 77 119, .red 79 65, .red 81 63,
    .red 82 90, .red 83 59, .red 84 27, .red 84 88, .red 86 69, .red 87 99, .red 92 89, .red 93 51,
    .red 101 54, .red 118 37, .blue 1 148, .blue 2 127, .blue 2 136, .blue 2 159, .blue 3 148, .blue 4 119,
    .blue 6 108, .blue 7 143, .blue 8 27, .blue 8 76, .blue 8 86, .blue 8 103, .blue 9 59, .blue 9 88,
    .blue 9 110, .blue 10 86, .blue 12 59, .blue 13 37, .blue 13 40, .pair 19, .pair 34, .pair 50,
    .pair 61, .pair 63, .pair 82, .pair 90, .pair 95, .pair 104, .guard (261, false), .guard (262, false),
    .guard (263, false), .guard (264, false), .guard (267, false), .guard (270, false), .guard (271, false), .guard (275, true), .guard (258, true), .guard (243, true),
    .guard (229, false), .guard (247, false), .guard (250, false), .guard (256, true), .guard (205, false), .guard (202, false), .guard (214, true), .guard (221, false),
    .guard (213, false), .guard (225, true), .guard (197, true), .guard (181, false), .guard (187, true), .guard (227, true), .guard (171, false), .guard (186, false),
    .guard (191, false), .guard (216, true), .guard (168, false), .guard (165, false), .guard (166, false), .guard (173, true), .guard (222, false), .guard (248, false),
    .guard (242, true), .guard (182, true)]

def trace126 : List RUP.Step :=
  [([(156, false), (129, false), (143, false)], [190, 130, 183, 121, 122, 109, 202, 165, 198, 176, 119, 186, 102, 17, 30, 194, 70, 22, 197, 174, 97, 77, 95, 182, 65, 187, 40, 177, 175, 158, 178, 150, 27, 201, 117, 57, 112, 189, 107, 75, 53, 58, 160, 54, 180, 62, 16, 24, 184, 20, 149, 26, 87, 162, 69, 48, 51, 25, 33, 8, 171, 155, 120, 137, 166, 52, 164, 1, 110, 88, 31, 159, 199, 38, 179, 170, 157]),
   ([(156, false), (129, false), (143, true), (142, false)], [202, 104, 190, 122, 165, 189, 86, 180, 125, 187, 174, 126, 198, 194, 83, 201, 88, 69, 175, 82, 183, 54, 63, 99, 61, 177, 19, 41, 168, 154, 132, 109, 118, 21, 110, 70, 53, 195, 72, 56, 176, 159, 25, 158, 200, 152, 90, 119, 23, 36, 196, 191, 186, 91, 31, 45, 192, 48, 67, 18, 60, 142, 163, 102, 30, 111, 197, 97, 14, 5, 182, 65, 40, 148]),
   ([(156, false), (129, false), (143, true), (142, true)], [174, 138, 187, 175, 113, 198, 30, 202, 194, 70, 176, 89, 161, 111, 189, 183, 46, 69, 197, 186, 50, 180, 81, 97, 190, 94, 188, 23, 58, 45, 193, 43, 99, 51, 7, 32, 178, 78, 169, 173, 146, 106, 141, 136, 127, 119, 102, 83, 39, 182, 65, 40, 177, 158, 150, 66, 100, 116, 103, 75, 91, 181, 73, 10, 167, 156]),
   ([(156, false), (129, false), (143, true)], [204, 205]),
   ([(156, false), (129, false)], [203, 206]),
   ([(156, false), (129, true), (142, false)], [187, 174, 126, 198, 175, 132, 183, 109, 202, 180, 125, 189, 118, 21, 110, 194, 70, 55, 195, 72, 190, 56, 176, 159, 61, 25, 158, 200, 152, 64, 201, 105, 30, 76, 112, 113, 162, 111, 12, 191, 54, 186, 67, 108, 96, 185, 40, 145, 2, 11, 161, 23, 50, 82, 93, 77, 48, 62, 144]),
   ([(156, false), (129, true), (142, true)], [198, 176, 119, 186, 102, 194, 83, 30, 202, 70, 174, 111, 197, 97, 180, 125, 187, 76, 201, 112, 175, 113, 183, 162, 12, 191, 35, 54, 67, 43, 96, 185, 40, 145, 77, 95, 182, 65, 177, 158, 178, 150, 131, 190, 130, 133, 89, 161, 189, 46, 98, 50, 81, 188, 141, 66, 135, 134, 126, 75, 23, 93, 48, 68, 73, 151, 124, 115, 137, 128, 121, 59, 129, 49, 28, 165, 4, 88, 82, 63, 99, 61, 19, 41, 168, 154, 74, 3, 114, 37, 62, 144, 34, 147]),
   ([(156, false), (129, true)], [208, 209]),
   ([(156, false)], [207, 210]),
   ([(156, true)], [198, 175, 132, 202, 194, 70, 183, 162, 187, 201, 88, 161, 189, 55, 46, 12, 197, 195, 85, 180, 81, 82, 190, 160, 35, 31, 139, 101, 13, 42, 186, 67, 63, 47, 176, 159, 24, 143, 80, 83, 44, 92, 40, 20, 19, 179, 9, 172, 153, 79, 125, 118, 110, 56, 6, 25, 158, 200, 152, 71, 174, 123, 113, 84, 36, 89, 111, 119, 102, 97, 15, 182, 65, 177, 178, 150, 98, 50, 140, 29]),
   ([], [211, 212])]

theorem origins126 : rows126.all (Origin.valid cube126) = true := by decide +kernel

theorem replay126 : RUP.replay (formula rows126).clauses trace126 = true := by decide +kernel

theorem excludes126 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube126) : False :=
  exclude rows126 cube126 trace126 origins126 replay126 f hs hc

#print axioms excludes126

end Green17Bridge.Sparse
