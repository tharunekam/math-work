import ResidualCases

namespace Green17Bridge.Frozen

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube468 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, false), (257, false), (255, false), (259, true), (213, false), (221, false), (217, false), (225, false), (229, false), (233, true), (244, false), (242, true), (205, false), (211, true), (190, false), (195, false), (200, false), (210, false), (220, false), (215, true), (177, false), (183, true), (216, false), (228, false), (234, false), (252, false), (231, true), (196, false), (192, false), (212, true), (178, true), (157, true)]

def trace468 : List RUP.Step :=
  [([(185, false)], [21654, 21633, 12166, 21645, 21635, 12505, 10948, 21653, 21526, 21643, 7348, 21637, 21618, 10791, 1266, 7375, 21617, 9868, 21640, 6028, 763, 3895, 21619, 5374, 21605, 21614, 20959, 11831, 21527, 7778, 6685, 21627, 10792, 10043, 21655, 5277, 7986, 7127, 10974, 458, 21638, 4114, 6281, 21630, 4157, 6054, 21634, 21624, 21604, 21613, 20958, 21650, 11654, 7130, 4856, 6508, 5591, 21629, 21647, 20638]),
   ([(185, true)], [21653, 21627, 10792, 21650, 21507, 21655, 21643, 7130, 21617, 10250, 21633, 21505, 21637, 5566, 21638, 9868, 21652, 4856, 8834, 21639, 21651, 4618, 21645, 4114, 21640, 19367, 21540, 21654, 5277, 7986, 7127, 10974, 21618, 10043, 4358, 6281, 21630, 21635, 4157, 6054, 21634, 21624, 21604, 20949, 9804, 1266, 21644, 15020, 21636, 8050, 21628, 21629, 21631, 21632, 20086]),
   ([], [21656, 21657])]

theorem replay468 : RUP.replay (restrictCube counterexampleCNF cube468).clauses trace468 = true := by
  decide +kernel

theorem excludes468 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube468) : False :=
  exclude_verified_cube _ _ _ replay468 f hs hg

#print axioms excludes468

def cube166 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, false), (242, true), (212, true), (155, false), (137, false), (173, true), (119, true), (122, false), (140, false), (131, true), (98, false), (86, true), (116, true), (35, false), (29, false), (83, false), (23, true), (62, false), (44, false), (38, true), (147, true), (207, false), (191, true), (75, false), (43, true), (97, true), (162, true)]

def trace166 : List RUP.Step :=
  [([(106, false)], [21648, 21633, 3328, 21637, 4062, 21630, 21618, 10607, 21650, 5524, 21639, 16407, 21634, 6870, 21624, 21646, 21652, 21653, 6570, 21643, 2499, 21627, 8990, 21635, 21644, 21621, 18450, 21647, 18351, 3088, 21629, 14177, 21640, 14607, 21623, 5341, 21622, 4157, 6712, 1335, 21315, 13234, 8861, 10936, 3287, 2022, 21526, 21617, 12040, 9587, 6496, 21654, 9445, 8050, 21491, 9028, 10438, 1330, 20640, 8793, 7542, 6448, 9990, 13107, 19851, 11807, 21517, 1534, 12672, 15439, 13174, 6970, 21628, 9034, 3402, 20294, 2087]),
   ([(106, true)], [21639, 21627, 21617, 16828, 21652, 21650, 14936, 21629, 12505, 21637, 21648, 2022, 21633, 3088, 21618, 16407, 21634, 21621, 13602, 21647, 21640, 15439, 21654, 9990, 21491, 21630, 3895, 21480, 21653, 15248, 21478, 21613, 21178, 7713, 21623, 10936, 16676, 21526, 698, 3328, 12040, 3077, 7561, 736, 6496, 9445, 8050, 9028, 10438, 20633]),
   ([], [21655, 21656])]

theorem replay166 : RUP.replay (restrictCube counterexampleCNF cube166).clauses trace166 = true := by
  decide +kernel

theorem excludes166 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f cube166) : False :=
  exclude_verified_cube _ _ _ replay166 f hs hg

#print axioms excludes166

end Green17Bridge.Frozen
