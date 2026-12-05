import SparseCore
import CaseTree

namespace Green17Bridge.Parity1242Third31
set_option maxRecDepth 300000
set_option maxHeartbeats 0

private theorem strengthen {small large : List (Literal Nat)}
    (h : ExcludesCube counterexampleCNF small)
    (mem : small.all (fun l => large.contains l) = true) : ExcludesCube counterexampleCNF large := by
  intro f hf hm
  apply h f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp mem l hl)

def guard1 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true)]
def guard2 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true)]
def guard3 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, true)]
private def rows3 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, true), .end277, .pair 35, .red 31 210]
private theorem rup3 : ExcludesCube counterexampleCNF guard3 :=
  Sparse.exclude rows3 guard3 [([], (List.range rows3.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard4 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, true)]
def guard5 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, true)]
private def rows5 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, true), .end277, .pair 35]
private theorem rup5 : ExcludesCube counterexampleCNF guard5 :=
  Sparse.exclude rows5 guard5 [([], (List.range rows5.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard6 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true)]
def guard7 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, true)]
def guard8 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, true)]
def guard9 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, true)]
def guard10 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, true)]
private def rows10 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, true), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182, .red 14 212, .pair 73, .pair 36, .red 69 134, .red 56 147, .red 4 204, .red 37 166, .red 7 196]
private theorem rup10 : ExcludesCube counterexampleCNF guard10 :=
  Sparse.exclude rows10 guard10 [([], (List.range rows10.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard11 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, true)]
private def rows11 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, true), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182, .red 14 212, .pair 73, .pair 36, .red 69 134, .red 56 147, .red 4 204, .red 37 166, .red 9 194]
private theorem rup11 : ExcludesCube counterexampleCNF guard11 :=
  Sparse.exclude rows11 guard11 [([], (List.range rows11.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard12 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, true)]
def guard13 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, true)]
def guard14 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, true)]
def guard15 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, true)]
private def rows15 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, true), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186]
private theorem rup15 : ExcludesCube counterexampleCNF guard15 :=
  Sparse.exclude rows15 guard15 [([], (List.range rows15.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard16 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, true)]
def guard17 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, true)]
private def rows17 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, true), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182]
private theorem rup17 : ExcludesCube counterexampleCNF guard17 :=
  Sparse.exclude rows17 guard17 [([], (List.range rows17.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard18 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, true)]
def guard19 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, true)]
def guard20 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, true)]
def guard21 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, true)]
def guard22 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, true)]
def guard23 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, true), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, true)]
def guard24 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, true)]
def guard25 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, true)]
def guard26 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true)]
def guard27 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, true)]
def guard28 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true)]
def guard29 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, true)]
def guard30 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, true)]
private def rows30 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182, .red 14 212, .pair 79, .red 75 122, .red 62 135, .red 6 198, .red 13 184, .pair 83, .red 79 114, .red 3 190]
private theorem rup30 : ExcludesCube counterexampleCNF guard30 :=
  Sparse.exclude rows30 guard30 [([], (List.range rows30.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard31 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, true)]
def guard32 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, true)]
private def rows32 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186]
private theorem rup32 : ExcludesCube counterexampleCNF guard32 :=
  Sparse.exclude rows32 guard32 [([], (List.range rows32.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard33 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, true)]
private def rows33 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182, .red 14 212, .pair 79, .red 75 122, .red 62 135, .red 6 198, .red 13 184]
private theorem rup33 : ExcludesCube counterexampleCNF guard33 :=
  Sparse.exclude rows33 guard33 [([], (List.range rows33.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard34 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, true)]
private def rows34 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182]
private theorem rup34 : ExcludesCube counterexampleCNF guard34 :=
  Sparse.exclude rows34 guard34 [([], (List.range rows34.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard35 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, true)]
def guard36 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, true)]
def guard37 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, true)]
private def rows37 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .guard (176, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 14 212, .pair 79, .red 75 122, .red 62 135, .red 6 198, .pair 83, .red 79 114, .red 66 127, .red 8 194, .red 17 176]
private theorem rup37 : ExcludesCube counterexampleCNF guard37 :=
  Sparse.exclude rows37 guard37 [([], (List.range rows37.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard38 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, true)]
private def rows38 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, true), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .guard (176, false), .guard (174, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 14 212, .pair 79, .red 75 122, .red 62 135, .red 6 198, .pair 83, .red 79 114, .red 66 127, .red 8 194, .red 19 174]
private theorem rup38 : ExcludesCube counterexampleCNF guard38 :=
  Sparse.exclude rows38 guard38 [([], (List.range rows38.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard39 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, true)]
def guard40 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, true)]
def guard41 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, true)]
def guard42 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, true)]
def guard43 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, true)]
def guard44 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, false), (162, true)]
def guard45 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, true), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, false), (162, false), (160, true)]
def guard46 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, true)]
def guard47 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, true)]
def guard48 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, true)]
def guard49 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, true)]
private def rows49 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186]
private theorem rup49 : ExcludesCube counterexampleCNF guard49 :=
  Sparse.exclude rows49 guard49 [([], (List.range rows49.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard50 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, true)]
private def rows50 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182, .red 14 212, .pair 79, .red 75 122, .red 62 135, .red 6 198, .red 13 184]
private theorem rup50 : ExcludesCube counterexampleCNF guard50 :=
  Sparse.exclude rows50 guard50 [([], (List.range rows50.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard51 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, true)]
private def rows51 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182]
private theorem rup51 : ExcludesCube counterexampleCNF guard51 :=
  Sparse.exclude rows51 guard51 [([], (List.range rows51.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard52 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, true)]
def guard53 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, true)]
def guard54 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, true)]
def guard55 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, true)]
def guard56 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, true)]
def guard57 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, true)]
def guard58 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, true)]
def guard59 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, true)]
def guard60 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, true)]
def guard61 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, true)]
def guard62 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, true)]
def guard63 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, true)]
def guard64 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, true)]
def guard65 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, true)]
def guard66 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, true)]
private def rows66 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .red 27 186]
private theorem rup66 : ExcludesCube counterexampleCNF guard66 :=
  Sparse.exclude rows66 guard66 [([], (List.range rows66.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard67 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, true)]
def guard68 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, true)]
private def rows68 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 29 182]
private theorem rup68 : ExcludesCube counterexampleCNF guard68 :=
  Sparse.exclude rows68 guard68 [([], (List.range rows68.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard69 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, true)]
def guard70 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, true), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, true)]
private def rows70 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, true), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, true), .end277, .red 18 223, .pair 63, .red 59 154, .red 46 167, .pair 65, .red 0 212, .pair 32, .red 48 163, .red 30 212, .red 14 212, .blue 5 180]
private theorem rup70 : ExcludesCube counterexampleCNF guard70 :=
  Sparse.exclude rows70 guard70 [([], (List.range rows70.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard71 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, true)]
private def rows71 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, true), .end277, .pair 35, .red 31 210]
private theorem rup71 : ExcludesCube counterexampleCNF guard71 :=
  Sparse.exclude rows71 guard71 [([], (List.range rows71.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard72 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, true)]
private def rows72 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, true), .end277, .pair 35, .red 18 223, .blue 3 212]
private theorem rup72 : ExcludesCube counterexampleCNF guard72 :=
  Sparse.exclude rows72 guard72 [([], (List.range rows72.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard73 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, true)]
private def rows73 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, true), .end277, .pair 35]
private theorem rup73 : ExcludesCube counterexampleCNF guard73 :=
  Sparse.exclude rows73 guard73 [([], (List.range rows73.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard74 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, true)]
private def rows74 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, true), .end277, .red 18 223, .blue 3 212]
private theorem rup74 : ExcludesCube counterexampleCNF guard74 :=
  Sparse.exclude rows74 guard74 [([], (List.range rows74.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard75 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, true)]
private def rows75 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, true), .end277, .red 18 223, .blue 3 212]
private theorem rup75 : ExcludesCube counterexampleCNF guard75 :=
  Sparse.exclude rows75 guard75 [([], (List.range rows75.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard76 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, true)]
private def rows76 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, true), .end277, .red 18 223, .blue 3 212]
private theorem rup76 : ExcludesCube counterexampleCNF guard76 :=
  Sparse.exclude rows76 guard76 [([], (List.range rows76.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard77 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, true)]
private def rows77 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, true), .end277, .red 18 223, .blue 3 212]
private theorem rup77 : ExcludesCube counterexampleCNF guard77 :=
  Sparse.exclude rows77 guard77 [([], (List.range rows77.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard78 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, true)]
private def rows78 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, true), .end277, .red 18 223, .blue 3 212]
private theorem rup78 : ExcludesCube counterexampleCNF guard78 :=
  Sparse.exclude rows78 guard78 [([], (List.range rows78.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard79 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, true)]
private def rows79 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, true), .end277, .red 18 223, .blue 3 212]
private theorem rup79 : ExcludesCube counterexampleCNF guard79 :=
  Sparse.exclude rows79 guard79 [([], (List.range rows79.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard80 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, true)]
private def rows80 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, true), .end277, .red 18 223, .blue 3 212]
private theorem rup80 : ExcludesCube counterexampleCNF guard80 :=
  Sparse.exclude rows80 guard80 [([], (List.range rows80.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard81 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, true)]
private def rows81 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, true), .end277, .red 18 223, .blue 3 212]
private theorem rup81 : ExcludesCube counterexampleCNF guard81 :=
  Sparse.exclude rows81 guard81 [([], (List.range rows81.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard82 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, true)]
private def rows82 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, true), .end277, .red 18 223, .blue 3 212]
private theorem rup82 : ExcludesCube counterexampleCNF guard82 :=
  Sparse.exclude rows82 guard82 [([], (List.range rows82.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard83 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, true)]
private def rows83 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, true), .end277, .red 18 223, .blue 3 212]
private theorem rup83 : ExcludesCube counterexampleCNF guard83 :=
  Sparse.exclude rows83 guard83 [([], (List.range rows83.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard84 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, true)]
private def rows84 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, true), .end277, .red 18 223, .blue 3 212]
private theorem rup84 : ExcludesCube counterexampleCNF guard84 :=
  Sparse.exclude rows84 guard84 [([], (List.range rows84.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard85 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, true)]
private def rows85 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, true), .end277, .red 18 223, .blue 3 212]
private theorem rup85 : ExcludesCube counterexampleCNF guard85 :=
  Sparse.exclude rows85 guard85 [([], (List.range rows85.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def guard86 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true), (212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, true)]
private def rows86 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, true), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, true), .end277, .red 18 223, .blue 3 212]
private theorem rup86 : ExcludesCube counterexampleCNF guard86 :=
  Sparse.exclude rows86 guard86 [([], (List.range rows86.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)


private def noRed28 : List (Literal Nat) := [(192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, false), (162, false), (160, false)]
private def edge28 : List Sparse.Origin := [.guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .guard (176, false), .guard (174, false), .guard (172, false), .guard (170, false), .guard (168, false), .guard (166, false), .guard (164, false), .guard (162, false), .guard (160, false), .blue 1 160]
private theorem exhausted28 : ExcludesCube counterexampleCNF noRed28 :=
  Sparse.exclude edge28 noRed28 [([], (List.range edge28.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem cover28
    (h29 : ExcludesCube counterexampleCNF guard29)
    (h30 : ExcludesCube counterexampleCNF guard30)
    (h31 : ExcludesCube counterexampleCNF guard31)
    (h32 : ExcludesCube counterexampleCNF guard32)
    (h33 : ExcludesCube counterexampleCNF guard33)
    (h34 : ExcludesCube counterexampleCNF guard34)
    (h35 : ExcludesCube counterexampleCNF guard35)
    (h36 : ExcludesCube counterexampleCNF guard36)
    (h37 : ExcludesCube counterexampleCNF guard37)
    (h38 : ExcludesCube counterexampleCNF guard38)
    (h39 : ExcludesCube counterexampleCNF guard39)
    (h40 : ExcludesCube counterexampleCNF guard40)
    (h41 : ExcludesCube counterexampleCNF guard41)
    (h42 : ExcludesCube counterexampleCNF guard42)
    (h43 : ExcludesCube counterexampleCNF guard43)
    (h44 : ExcludesCube counterexampleCNF guard44)
    (h45 : ExcludesCube counterexampleCNF guard45) :
    ExcludesCube counterexampleCNF guard28 := by
  apply excludesCube_split _ _ 192
  · exact strengthen h29 (by decide +kernel)
  · apply excludesCube_split _ _ 190
    · exact strengthen h30 (by decide +kernel)
    · apply excludesCube_split _ _ 188
      · exact strengthen h31 (by decide +kernel)
      · apply excludesCube_split _ _ 186
        · exact strengthen h32 (by decide +kernel)
        · apply excludesCube_split _ _ 184
          · exact strengthen h33 (by decide +kernel)
          · apply excludesCube_split _ _ 182
            · exact strengthen h34 (by decide +kernel)
            · apply excludesCube_split _ _ 180
              · exact strengthen h35 (by decide +kernel)
              · apply excludesCube_split _ _ 178
                · exact strengthen h36 (by decide +kernel)
                · apply excludesCube_split _ _ 176
                  · exact strengthen h37 (by decide +kernel)
                  · apply excludesCube_split _ _ 174
                    · exact strengthen h38 (by decide +kernel)
                    · apply excludesCube_split _ _ 172
                      · exact strengthen h39 (by decide +kernel)
                      · apply excludesCube_split _ _ 170
                        · exact strengthen h40 (by decide +kernel)
                        · apply excludesCube_split _ _ 168
                          · exact strengthen h41 (by decide +kernel)
                          · apply excludesCube_split _ _ 166
                            · exact strengthen h42 (by decide +kernel)
                            · apply excludesCube_split _ _ 164
                              · exact strengthen h43 (by decide +kernel)
                              · apply excludesCube_split _ _ 162
                                · exact strengthen h44 (by decide +kernel)
                                · apply excludesCube_split _ _ 160
                                  · exact strengthen h45 (by decide +kernel)
                                  · exact strengthen exhausted28 (by decide +kernel)

private def noRed26 : List (Literal Nat) := [(196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false), (168, false), (166, false), (164, false)]
private def edge26 : List Sparse.Origin := [.guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .guard (176, false), .guard (174, false), .guard (172, false), .guard (170, false), .guard (168, false), .guard (166, false), .guard (164, false), .blue 1 164]
private theorem exhausted26 : ExcludesCube counterexampleCNF noRed26 :=
  Sparse.exclude edge26 noRed26 [([], (List.range edge26.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem cover26
    (h27 : ExcludesCube counterexampleCNF guard27)
    (h28 : ExcludesCube counterexampleCNF guard28)
    (h46 : ExcludesCube counterexampleCNF guard46)
    (h47 : ExcludesCube counterexampleCNF guard47)
    (h48 : ExcludesCube counterexampleCNF guard48)
    (h49 : ExcludesCube counterexampleCNF guard49)
    (h50 : ExcludesCube counterexampleCNF guard50)
    (h51 : ExcludesCube counterexampleCNF guard51)
    (h52 : ExcludesCube counterexampleCNF guard52)
    (h53 : ExcludesCube counterexampleCNF guard53)
    (h54 : ExcludesCube counterexampleCNF guard54)
    (h55 : ExcludesCube counterexampleCNF guard55)
    (h56 : ExcludesCube counterexampleCNF guard56)
    (h57 : ExcludesCube counterexampleCNF guard57)
    (h58 : ExcludesCube counterexampleCNF guard58)
    (h59 : ExcludesCube counterexampleCNF guard59)
    (h60 : ExcludesCube counterexampleCNF guard60) :
    ExcludesCube counterexampleCNF guard26 := by
  apply excludesCube_split _ _ 196
  · exact strengthen h27 (by decide +kernel)
  · apply excludesCube_split _ _ 194
    · exact strengthen h28 (by decide +kernel)
    · apply excludesCube_split _ _ 192
      · exact strengthen h46 (by decide +kernel)
      · apply excludesCube_split _ _ 190
        · exact strengthen h47 (by decide +kernel)
        · apply excludesCube_split _ _ 188
          · exact strengthen h48 (by decide +kernel)
          · apply excludesCube_split _ _ 186
            · exact strengthen h49 (by decide +kernel)
            · apply excludesCube_split _ _ 184
              · exact strengthen h50 (by decide +kernel)
              · apply excludesCube_split _ _ 182
                · exact strengthen h51 (by decide +kernel)
                · apply excludesCube_split _ _ 180
                  · exact strengthen h52 (by decide +kernel)
                  · apply excludesCube_split _ _ 178
                    · exact strengthen h53 (by decide +kernel)
                    · apply excludesCube_split _ _ 176
                      · exact strengthen h54 (by decide +kernel)
                      · apply excludesCube_split _ _ 174
                        · exact strengthen h55 (by decide +kernel)
                        · apply excludesCube_split _ _ 172
                          · exact strengthen h56 (by decide +kernel)
                          · apply excludesCube_split _ _ 170
                            · exact strengthen h57 (by decide +kernel)
                            · apply excludesCube_split _ _ 168
                              · exact strengthen h58 (by decide +kernel)
                              · apply excludesCube_split _ _ 166
                                · exact strengthen h59 (by decide +kernel)
                                · apply excludesCube_split _ _ 164
                                  · exact strengthen h60 (by decide +kernel)
                                  · exact strengthen exhausted26 (by decide +kernel)

private def noRed6 : List (Literal Nat) := [(202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false), (176, false), (174, false), (172, false), (170, false)]
private def edge6 : List Sparse.Origin := [.guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .guard (176, false), .guard (174, false), .guard (172, false), .guard (170, false), .blue 1 170]
private theorem exhausted6 : ExcludesCube counterexampleCNF noRed6 :=
  Sparse.exclude edge6 noRed6 [([], (List.range edge6.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem cover6
    (h7 : ExcludesCube counterexampleCNF guard7)
    (h8 : ExcludesCube counterexampleCNF guard8)
    (h9 : ExcludesCube counterexampleCNF guard9)
    (h10 : ExcludesCube counterexampleCNF guard10)
    (h11 : ExcludesCube counterexampleCNF guard11)
    (h12 : ExcludesCube counterexampleCNF guard12)
    (h13 : ExcludesCube counterexampleCNF guard13)
    (h14 : ExcludesCube counterexampleCNF guard14)
    (h15 : ExcludesCube counterexampleCNF guard15)
    (h16 : ExcludesCube counterexampleCNF guard16)
    (h17 : ExcludesCube counterexampleCNF guard17)
    (h18 : ExcludesCube counterexampleCNF guard18)
    (h19 : ExcludesCube counterexampleCNF guard19)
    (h20 : ExcludesCube counterexampleCNF guard20)
    (h21 : ExcludesCube counterexampleCNF guard21)
    (h22 : ExcludesCube counterexampleCNF guard22)
    (h23 : ExcludesCube counterexampleCNF guard23) :
    ExcludesCube counterexampleCNF guard6 := by
  apply excludesCube_split _ _ 202
  · exact strengthen h7 (by decide +kernel)
  · apply excludesCube_split _ _ 200
    · exact strengthen h8 (by decide +kernel)
    · apply excludesCube_split _ _ 198
      · exact strengthen h9 (by decide +kernel)
      · apply excludesCube_split _ _ 196
        · exact strengthen h10 (by decide +kernel)
        · apply excludesCube_split _ _ 194
          · exact strengthen h11 (by decide +kernel)
          · apply excludesCube_split _ _ 192
            · exact strengthen h12 (by decide +kernel)
            · apply excludesCube_split _ _ 190
              · exact strengthen h13 (by decide +kernel)
              · apply excludesCube_split _ _ 188
                · exact strengthen h14 (by decide +kernel)
                · apply excludesCube_split _ _ 186
                  · exact strengthen h15 (by decide +kernel)
                  · apply excludesCube_split _ _ 184
                    · exact strengthen h16 (by decide +kernel)
                    · apply excludesCube_split _ _ 182
                      · exact strengthen h17 (by decide +kernel)
                      · apply excludesCube_split _ _ 180
                        · exact strengthen h18 (by decide +kernel)
                        · apply excludesCube_split _ _ 178
                          · exact strengthen h19 (by decide +kernel)
                          · apply excludesCube_split _ _ 176
                            · exact strengthen h20 (by decide +kernel)
                            · apply excludesCube_split _ _ 174
                              · exact strengthen h21 (by decide +kernel)
                              · apply excludesCube_split _ _ 172
                                · exact strengthen h22 (by decide +kernel)
                                · apply excludesCube_split _ _ 170
                                  · exact strengthen h23 (by decide +kernel)
                                  · exact strengthen exhausted6 (by decide +kernel)

private def noRed2 : List (Literal Nat) := [(210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false), (178, false)]
private def edge2 : List Sparse.Origin := [.guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .guard (178, false), .blue 1 178]
private theorem exhausted2 : ExcludesCube counterexampleCNF noRed2 :=
  Sparse.exclude edge2 noRed2 [([], (List.range edge2.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem cover2
    (h3 : ExcludesCube counterexampleCNF guard3)
    (h4 : ExcludesCube counterexampleCNF guard4)
    (h5 : ExcludesCube counterexampleCNF guard5)
    (h6 : ExcludesCube counterexampleCNF guard6)
    (h24 : ExcludesCube counterexampleCNF guard24)
    (h25 : ExcludesCube counterexampleCNF guard25)
    (h26 : ExcludesCube counterexampleCNF guard26)
    (h61 : ExcludesCube counterexampleCNF guard61)
    (h62 : ExcludesCube counterexampleCNF guard62)
    (h63 : ExcludesCube counterexampleCNF guard63)
    (h64 : ExcludesCube counterexampleCNF guard64)
    (h65 : ExcludesCube counterexampleCNF guard65)
    (h66 : ExcludesCube counterexampleCNF guard66)
    (h67 : ExcludesCube counterexampleCNF guard67)
    (h68 : ExcludesCube counterexampleCNF guard68)
    (h69 : ExcludesCube counterexampleCNF guard69)
    (h70 : ExcludesCube counterexampleCNF guard70) :
    ExcludesCube counterexampleCNF guard2 := by
  apply excludesCube_split _ _ 210
  · exact strengthen h3 (by decide +kernel)
  · apply excludesCube_split _ _ 208
    · exact strengthen h4 (by decide +kernel)
    · apply excludesCube_split _ _ 206
      · exact strengthen h5 (by decide +kernel)
      · apply excludesCube_split _ _ 204
        · exact strengthen h6 (by decide +kernel)
        · apply excludesCube_split _ _ 202
          · exact strengthen h24 (by decide +kernel)
          · apply excludesCube_split _ _ 200
            · exact strengthen h25 (by decide +kernel)
            · apply excludesCube_split _ _ 198
              · exact strengthen h26 (by decide +kernel)
              · apply excludesCube_split _ _ 196
                · exact strengthen h61 (by decide +kernel)
                · apply excludesCube_split _ _ 194
                  · exact strengthen h62 (by decide +kernel)
                  · apply excludesCube_split _ _ 192
                    · exact strengthen h63 (by decide +kernel)
                    · apply excludesCube_split _ _ 190
                      · exact strengthen h64 (by decide +kernel)
                      · apply excludesCube_split _ _ 188
                        · exact strengthen h65 (by decide +kernel)
                        · apply excludesCube_split _ _ 186
                          · exact strengthen h66 (by decide +kernel)
                          · apply excludesCube_split _ _ 184
                            · exact strengthen h67 (by decide +kernel)
                            · apply excludesCube_split _ _ 182
                              · exact strengthen h68 (by decide +kernel)
                              · apply excludesCube_split _ _ 180
                                · exact strengthen h69 (by decide +kernel)
                                · apply excludesCube_split _ _ 178
                                  · exact strengthen h70 (by decide +kernel)
                                  · exact strengthen exhausted2 (by decide +kernel)

private def noRed1 : List (Literal Nat) := [(212, false), (210, false), (208, false), (206, false), (204, false), (202, false), (200, false), (198, false), (196, false), (194, false), (192, false), (190, false), (188, false), (186, false), (184, false), (182, false), (180, false)]
private def edge1 : List Sparse.Origin := [.guard (212, false), .guard (210, false), .guard (208, false), .guard (206, false), .guard (204, false), .guard (202, false), .guard (200, false), .guard (198, false), .guard (196, false), .guard (194, false), .guard (192, false), .guard (190, false), .guard (188, false), .guard (186, false), .guard (184, false), .guard (182, false), .guard (180, false), .blue 1 180]
private theorem exhausted1 : ExcludesCube counterexampleCNF noRed1 :=
  Sparse.exclude edge1 noRed1 [([], (List.range edge1.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem cover1
    (h2 : ExcludesCube counterexampleCNF guard2)
    (h71 : ExcludesCube counterexampleCNF guard71)
    (h72 : ExcludesCube counterexampleCNF guard72)
    (h73 : ExcludesCube counterexampleCNF guard73)
    (h74 : ExcludesCube counterexampleCNF guard74)
    (h75 : ExcludesCube counterexampleCNF guard75)
    (h76 : ExcludesCube counterexampleCNF guard76)
    (h77 : ExcludesCube counterexampleCNF guard77)
    (h78 : ExcludesCube counterexampleCNF guard78)
    (h79 : ExcludesCube counterexampleCNF guard79)
    (h80 : ExcludesCube counterexampleCNF guard80)
    (h81 : ExcludesCube counterexampleCNF guard81)
    (h82 : ExcludesCube counterexampleCNF guard82)
    (h83 : ExcludesCube counterexampleCNF guard83)
    (h84 : ExcludesCube counterexampleCNF guard84)
    (h85 : ExcludesCube counterexampleCNF guard85)
    (h86 : ExcludesCube counterexampleCNF guard86) :
    ExcludesCube counterexampleCNF guard1 := by
  apply excludesCube_split _ _ 212
  · exact strengthen h2 (by decide +kernel)
  · apply excludesCube_split _ _ 210
    · exact strengthen h71 (by decide +kernel)
    · apply excludesCube_split _ _ 208
      · exact strengthen h72 (by decide +kernel)
      · apply excludesCube_split _ _ 206
        · exact strengthen h73 (by decide +kernel)
        · apply excludesCube_split _ _ 204
          · exact strengthen h74 (by decide +kernel)
          · apply excludesCube_split _ _ 202
            · exact strengthen h75 (by decide +kernel)
            · apply excludesCube_split _ _ 200
              · exact strengthen h76 (by decide +kernel)
              · apply excludesCube_split _ _ 198
                · exact strengthen h77 (by decide +kernel)
                · apply excludesCube_split _ _ 196
                  · exact strengthen h78 (by decide +kernel)
                  · apply excludesCube_split _ _ 194
                    · exact strengthen h79 (by decide +kernel)
                    · apply excludesCube_split _ _ 192
                      · exact strengthen h80 (by decide +kernel)
                      · apply excludesCube_split _ _ 190
                        · exact strengthen h81 (by decide +kernel)
                        · apply excludesCube_split _ _ 188
                          · exact strengthen h82 (by decide +kernel)
                          · apply excludesCube_split _ _ 186
                            · exact strengthen h83 (by decide +kernel)
                            · apply excludesCube_split _ _ 184
                              · exact strengthen h84 (by decide +kernel)
                              · apply excludesCube_split _ _ 182
                                · exact strengthen h85 (by decide +kernel)
                                · apply excludesCube_split _ _ 180
                                  · exact strengthen h86 (by decide +kernel)
                                  · exact strengthen exhausted1 (by decide +kernel)

theorem join
    (h4 : ExcludesCube counterexampleCNF guard4)
    (h7 : ExcludesCube counterexampleCNF guard7)
    (h8 : ExcludesCube counterexampleCNF guard8)
    (h9 : ExcludesCube counterexampleCNF guard9)
    (h12 : ExcludesCube counterexampleCNF guard12)
    (h13 : ExcludesCube counterexampleCNF guard13)
    (h14 : ExcludesCube counterexampleCNF guard14)
    (h16 : ExcludesCube counterexampleCNF guard16)
    (h18 : ExcludesCube counterexampleCNF guard18)
    (h19 : ExcludesCube counterexampleCNF guard19)
    (h20 : ExcludesCube counterexampleCNF guard20)
    (h21 : ExcludesCube counterexampleCNF guard21)
    (h22 : ExcludesCube counterexampleCNF guard22)
    (h23 : ExcludesCube counterexampleCNF guard23)
    (h24 : ExcludesCube counterexampleCNF guard24)
    (h25 : ExcludesCube counterexampleCNF guard25)
    (h27 : ExcludesCube counterexampleCNF guard27)
    (h29 : ExcludesCube counterexampleCNF guard29)
    (h31 : ExcludesCube counterexampleCNF guard31)
    (h35 : ExcludesCube counterexampleCNF guard35)
    (h36 : ExcludesCube counterexampleCNF guard36)
    (h39 : ExcludesCube counterexampleCNF guard39)
    (h40 : ExcludesCube counterexampleCNF guard40)
    (h41 : ExcludesCube counterexampleCNF guard41)
    (h42 : ExcludesCube counterexampleCNF guard42)
    (h43 : ExcludesCube counterexampleCNF guard43)
    (h44 : ExcludesCube counterexampleCNF guard44)
    (h45 : ExcludesCube counterexampleCNF guard45)
    (h46 : ExcludesCube counterexampleCNF guard46)
    (h47 : ExcludesCube counterexampleCNF guard47)
    (h48 : ExcludesCube counterexampleCNF guard48)
    (h52 : ExcludesCube counterexampleCNF guard52)
    (h53 : ExcludesCube counterexampleCNF guard53)
    (h54 : ExcludesCube counterexampleCNF guard54)
    (h55 : ExcludesCube counterexampleCNF guard55)
    (h56 : ExcludesCube counterexampleCNF guard56)
    (h57 : ExcludesCube counterexampleCNF guard57)
    (h58 : ExcludesCube counterexampleCNF guard58)
    (h59 : ExcludesCube counterexampleCNF guard59)
    (h60 : ExcludesCube counterexampleCNF guard60)
    (h61 : ExcludesCube counterexampleCNF guard61)
    (h62 : ExcludesCube counterexampleCNF guard62)
    (h63 : ExcludesCube counterexampleCNF guard63)
    (h64 : ExcludesCube counterexampleCNF guard64)
    (h65 : ExcludesCube counterexampleCNF guard65)
    (h67 : ExcludesCube counterexampleCNF guard67)
    (h69 : ExcludesCube counterexampleCNF guard69) :
    ExcludesCube counterexampleCNF guard1 :=
  (cover1 (cover2 rup3 h4 rup5 (cover6 h7 h8 h9 rup10 rup11 h12 h13 h14 rup15 h16 rup17 h18 h19 h20 h21 h22 h23) h24 h25 (cover26 h27 (cover28 h29 rup30 h31 rup32 rup33 rup34 h35 h36 rup37 rup38 h39 h40 h41 h42 h43 h44 h45) h46 h47 h48 rup49 rup50 rup51 h52 h53 h54 h55 h56 h57 h58 h59 h60) h61 h62 h63 h64 h65 rup66 h67 rup68 h69 rup70) rup71 rup72 rup73 rup74 rup75 rup76 rup77 rup78 rup79 rup80 rup81 rup82 rup83 rup84 rup85 rup86)

end Green17Bridge.Parity1242Third31
#print axioms Green17Bridge.Parity1242Third31.join
