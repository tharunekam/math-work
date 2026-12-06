import SparseCore
import CaseTree

namespace Green17Bridge.FullHistorical1242
set_option maxRecDepth 300000
set_option maxHeartbeats 0

private theorem strengthen {small large : List (Literal Nat)}
    (h : ExcludesCube counterexampleCNF small)
    (mem : small.all (fun l => large.contains l) = true) : ExcludesCube counterexampleCNF large := by
  intro f hf hm
  apply h f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp mem l hl)


def historicalGuard : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true)]

def endpointTrue : List (Literal Nat) := [(276, true)]

private def rowsEndpoint : List Sparse.Origin := [.guard (276, true), .end276]
private theorem rupEndpoint : ExcludesCube counterexampleCNF endpointTrue :=
  Sparse.exclude rowsEndpoint endpointTrue [([], (List.range rowsEndpoint.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def g1 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false)]

def g1_2 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (272, true)]

def g1_3 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (270, true)]

def g1_4 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (268, true)]

def g1_5 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (266, true)]

def g1_6 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (264, true)]

def g1_7 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (262, true)]

def g1_8 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (260, true)]

def g1_9 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (258, true)]

def g1_10 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (256, true)]

def g1_11 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (254, true)]

def g1_12 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (252, true)]

def g1_13 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (250, true)]

def g1_14 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (248, true)]

def g1_15 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (246, true)]

def g1_16 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, true)]

def g1_17 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true)]

def g1_18 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true)]

def g1_17_18 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, true)]

def g1_17_19 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, true)]

def g1_17_20 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, true)]

def g1_17_21 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, true)]

def g1_17_22 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, true)]

def g1_17_23 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, true)]

def g1_17_24 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, true)]

def g1_17_25 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, true)]

def g1_17_26 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, true)]

def g1_17_27 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, true)]

def g1_17_28 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, true)]

def g1_17_29 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, true)]

def g1_17_30 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, true)]

def g1_17_31 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true)]

def g1_17_32 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, true)]

def g1_17_33 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, false), (210, true)]

def g1_17_34 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, true), (240, false), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, false), (210, false), (208, true)]

def g1_18_19 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, true)]

def g1_18_20 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, true)]

def g1_18_21 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, true)]

def g1_18_22 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, true)]

def g1_18_23 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, true)]

def g1_18_24 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, true)]

def g1_18_25 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, true)]

def g1_18_26 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, true)]

def g1_18_27 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, true)]

def g1_18_28 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, true)]

def g1_18_29 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, true)]

def g1_18_30 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, true)]

def g1_18_31 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, true)]

def g1_18_32 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, true)]

def g1_18_33 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, false), (210, true)]

def g1_18_34 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, false), (210, false), (208, true)]

def g1_18_35 : List (Literal Nat) := [(261, true), (248, false), (246, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false), (274, true), (276, false), (244, false), (242, false), (240, true), (238, false), (236, false), (234, false), (232, false), (230, false), (228, false), (226, false), (224, false), (222, false), (220, false), (218, false), (216, false), (214, false), (212, false), (210, false), (208, false), (206, true)]

private def rows1_2 : List Sparse.Origin := [.guard (272, false), .guard (272, true)]
private theorem rup1_2 : ExcludesCube counterexampleCNF g1_2 :=
  Sparse.exclude rows1_2 g1_2 [([], (List.range rows1_2.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_3 : List Sparse.Origin := [.guard (270, false), .guard (270, true)]
private theorem rup1_3 : ExcludesCube counterexampleCNF g1_3 :=
  Sparse.exclude rows1_3 g1_3 [([], (List.range rows1_3.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_4 : List Sparse.Origin := [.guard (268, false), .guard (268, true)]
private theorem rup1_4 : ExcludesCube counterexampleCNF g1_4 :=
  Sparse.exclude rows1_4 g1_4 [([], (List.range rows1_4.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_5 : List Sparse.Origin := [.guard (266, false), .guard (266, true)]
private theorem rup1_5 : ExcludesCube counterexampleCNF g1_5 :=
  Sparse.exclude rows1_5 g1_5 [([], (List.range rows1_5.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_6 : List Sparse.Origin := [.guard (264, false), .guard (264, true)]
private theorem rup1_6 : ExcludesCube counterexampleCNF g1_6 :=
  Sparse.exclude rows1_6 g1_6 [([], (List.range rows1_6.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_7 : List Sparse.Origin := [.guard (262, false), .guard (262, true)]
private theorem rup1_7 : ExcludesCube counterexampleCNF g1_7 :=
  Sparse.exclude rows1_7 g1_7 [([], (List.range rows1_7.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_8 : List Sparse.Origin := [.guard (260, false), .guard (260, true)]
private theorem rup1_8 : ExcludesCube counterexampleCNF g1_8 :=
  Sparse.exclude rows1_8 g1_8 [([], (List.range rows1_8.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_9 : List Sparse.Origin := [.guard (258, false), .guard (258, true)]
private theorem rup1_9 : ExcludesCube counterexampleCNF g1_9 :=
  Sparse.exclude rows1_9 g1_9 [([], (List.range rows1_9.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_10 : List Sparse.Origin := [.guard (256, false), .guard (256, true)]
private theorem rup1_10 : ExcludesCube counterexampleCNF g1_10 :=
  Sparse.exclude rows1_10 g1_10 [([], (List.range rows1_10.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_11 : List Sparse.Origin := [.guard (254, false), .guard (254, true)]
private theorem rup1_11 : ExcludesCube counterexampleCNF g1_11 :=
  Sparse.exclude rows1_11 g1_11 [([], (List.range rows1_11.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_12 : List Sparse.Origin := [.guard (252, false), .guard (252, true)]
private theorem rup1_12 : ExcludesCube counterexampleCNF g1_12 :=
  Sparse.exclude rows1_12 g1_12 [([], (List.range rows1_12.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_13 : List Sparse.Origin := [.guard (250, false), .guard (250, true)]
private theorem rup1_13 : ExcludesCube counterexampleCNF g1_13 :=
  Sparse.exclude rows1_13 g1_13 [([], (List.range rows1_13.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_14 : List Sparse.Origin := [.guard (248, false), .guard (248, true)]
private theorem rup1_14 : ExcludesCube counterexampleCNF g1_14 :=
  Sparse.exclude rows1_14 g1_14 [([], (List.range rows1_14.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_15 : List Sparse.Origin := [.guard (246, false), .guard (246, true)]
private theorem rup1_15 : ExcludesCube counterexampleCNF g1_15 :=
  Sparse.exclude rows1_15 g1_15 [([], (List.range rows1_15.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_16 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, true), .end277, .pair 16]
private theorem rup1_16 : ExcludesCube counterexampleCNF g1_16 :=
  Sparse.exclude rows1_16 g1_16 [([], (List.range rows1_16.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_17_33 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, false), .guard (212, false), .guard (210, true), .end277, .pair 35, .red 31 210]
private theorem rup1_17_33 : ExcludesCube counterexampleCNF g1_17_33 :=
  Sparse.exclude rows1_17_33 g1_17_33 [([], (List.range rows1_17_33.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_17_34 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, true), .guard (240, false), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, false), .guard (212, false), .guard (210, false), .guard (208, true), .end277, .pair 35, .red 18 223, .blue 3 212]
private theorem rup1_17_34 : ExcludesCube counterexampleCNF g1_17_34 :=
  Sparse.exclude rows1_17_34 g1_17_34 [([], (List.range rows1_17_34.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_18_34 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, false), .guard (240, true), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, false), .guard (212, false), .guard (210, false), .guard (208, true), .end277, .pair 37, .pair 18, .red 33 206, .red 20 219, .red 16 240, .blue 3 202]
private theorem rup1_18_34 : ExcludesCube counterexampleCNF g1_18_34 :=
  Sparse.exclude rows1_18_34 g1_18_34 [([], (List.range rows1_18_34.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private def rows1_18_35 : List Sparse.Origin := [.guard (261, true), .guard (248, false), .guard (246, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .guard (274, true), .guard (276, false), .guard (244, false), .guard (242, false), .guard (240, true), .guard (238, false), .guard (236, false), .guard (234, false), .guard (232, false), .guard (230, false), .guard (228, false), .guard (226, false), .guard (224, false), .guard (222, false), .guard (220, false), .guard (218, false), .guard (216, false), .guard (214, false), .guard (212, false), .guard (210, false), .guard (208, false), .guard (206, true), .end277, .pair 37, .pair 18, .red 33 206]
private theorem rup1_18_35 : ExcludesCube counterexampleCNF g1_18_35 :=
  Sparse.exclude rows1_18_35 g1_18_35 [([], (List.range rows1_18_35.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

def allBlue1_18 : List (Literal Nat) := [(206, false), (208, false), (210, false), (212, false), (214, false), (216, false), (218, false), (220, false), (222, false), (224, false), (226, false), (228, false), (230, false), (232, false), (234, false), (236, false), (238, false)]

private def rowsEnd1_18 : List Sparse.Origin := [.guard (206, false), .guard (208, false), .guard (210, false), .guard (212, false), .guard (214, false), .guard (216, false), .guard (218, false), .guard (220, false), .guard (222, false), .guard (224, false), .guard (226, false), .guard (228, false), .guard (230, false), .guard (232, false), .guard (234, false), .guard (236, false), .guard (238, false), .blue 1 206]
private theorem rupEnd1_18 : ExcludesCube counterexampleCNF allBlue1_18 :=
  Sparse.exclude rowsEnd1_18 allBlue1_18 [([], (List.range rowsEnd1_18.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem split1_18
    (h1_18_19 : ExcludesCube counterexampleCNF g1_18_19)
    (h1_18_20 : ExcludesCube counterexampleCNF g1_18_20)
    (h1_18_21 : ExcludesCube counterexampleCNF g1_18_21)
    (h1_18_22 : ExcludesCube counterexampleCNF g1_18_22)
    (h1_18_23 : ExcludesCube counterexampleCNF g1_18_23)
    (h1_18_24 : ExcludesCube counterexampleCNF g1_18_24)
    (h1_18_25 : ExcludesCube counterexampleCNF g1_18_25)
    (h1_18_26 : ExcludesCube counterexampleCNF g1_18_26)
    (h1_18_27 : ExcludesCube counterexampleCNF g1_18_27)
    (h1_18_28 : ExcludesCube counterexampleCNF g1_18_28)
    (h1_18_29 : ExcludesCube counterexampleCNF g1_18_29)
    (h1_18_30 : ExcludesCube counterexampleCNF g1_18_30)
    (h1_18_31 : ExcludesCube counterexampleCNF g1_18_31)
    (h1_18_32 : ExcludesCube counterexampleCNF g1_18_32)
    (h1_18_33 : ExcludesCube counterexampleCNF g1_18_33)
    (h1_18_34 : ExcludesCube counterexampleCNF g1_18_34)
    (h1_18_35 : ExcludesCube counterexampleCNF g1_18_35) :
    ExcludesCube counterexampleCNF g1_18 := by
  apply excludesCube_split _ _ 238
  · exact strengthen h1_18_19 (by decide +kernel)
  · apply excludesCube_split _ _ 236
    · exact strengthen h1_18_20 (by decide +kernel)
    · apply excludesCube_split _ _ 234
      · exact strengthen h1_18_21 (by decide +kernel)
      · apply excludesCube_split _ _ 232
        · exact strengthen h1_18_22 (by decide +kernel)
        · apply excludesCube_split _ _ 230
          · exact strengthen h1_18_23 (by decide +kernel)
          · apply excludesCube_split _ _ 228
            · exact strengthen h1_18_24 (by decide +kernel)
            · apply excludesCube_split _ _ 226
              · exact strengthen h1_18_25 (by decide +kernel)
              · apply excludesCube_split _ _ 224
                · exact strengthen h1_18_26 (by decide +kernel)
                · apply excludesCube_split _ _ 222
                  · exact strengthen h1_18_27 (by decide +kernel)
                  · apply excludesCube_split _ _ 220
                    · exact strengthen h1_18_28 (by decide +kernel)
                    · apply excludesCube_split _ _ 218
                      · exact strengthen h1_18_29 (by decide +kernel)
                      · apply excludesCube_split _ _ 216
                        · exact strengthen h1_18_30 (by decide +kernel)
                        · apply excludesCube_split _ _ 214
                          · exact strengthen h1_18_31 (by decide +kernel)
                          · apply excludesCube_split _ _ 212
                            · exact strengthen h1_18_32 (by decide +kernel)
                            · apply excludesCube_split _ _ 210
                              · exact strengthen h1_18_33 (by decide +kernel)
                              · apply excludesCube_split _ _ 208
                                · exact strengthen h1_18_34 (by decide +kernel)
                                · apply excludesCube_split _ _ 206
                                  · exact strengthen h1_18_35 (by decide +kernel)
                                  · exact strengthen rupEnd1_18 (by decide +kernel)

def allBlue1_17 : List (Literal Nat) := [(208, false), (210, false), (212, false), (214, false), (216, false), (218, false), (220, false), (222, false), (224, false), (226, false), (228, false), (230, false), (232, false), (234, false), (236, false), (238, false), (240, false)]

private def rowsEnd1_17 : List Sparse.Origin := [.guard (208, false), .guard (210, false), .guard (212, false), .guard (214, false), .guard (216, false), .guard (218, false), .guard (220, false), .guard (222, false), .guard (224, false), .guard (226, false), .guard (228, false), .guard (230, false), .guard (232, false), .guard (234, false), .guard (236, false), .guard (238, false), .guard (240, false), .blue 1 208]
private theorem rupEnd1_17 : ExcludesCube counterexampleCNF allBlue1_17 :=
  Sparse.exclude rowsEnd1_17 allBlue1_17 [([], (List.range rowsEnd1_17.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem split1_17
    (h1_17_18 : ExcludesCube counterexampleCNF g1_17_18)
    (h1_17_19 : ExcludesCube counterexampleCNF g1_17_19)
    (h1_17_20 : ExcludesCube counterexampleCNF g1_17_20)
    (h1_17_21 : ExcludesCube counterexampleCNF g1_17_21)
    (h1_17_22 : ExcludesCube counterexampleCNF g1_17_22)
    (h1_17_23 : ExcludesCube counterexampleCNF g1_17_23)
    (h1_17_24 : ExcludesCube counterexampleCNF g1_17_24)
    (h1_17_25 : ExcludesCube counterexampleCNF g1_17_25)
    (h1_17_26 : ExcludesCube counterexampleCNF g1_17_26)
    (h1_17_27 : ExcludesCube counterexampleCNF g1_17_27)
    (h1_17_28 : ExcludesCube counterexampleCNF g1_17_28)
    (h1_17_29 : ExcludesCube counterexampleCNF g1_17_29)
    (h1_17_30 : ExcludesCube counterexampleCNF g1_17_30)
    (h1_17_31 : ExcludesCube counterexampleCNF g1_17_31)
    (h1_17_32 : ExcludesCube counterexampleCNF g1_17_32)
    (h1_17_33 : ExcludesCube counterexampleCNF g1_17_33)
    (h1_17_34 : ExcludesCube counterexampleCNF g1_17_34) :
    ExcludesCube counterexampleCNF g1_17 := by
  apply excludesCube_split _ _ 240
  · exact strengthen h1_17_18 (by decide +kernel)
  · apply excludesCube_split _ _ 238
    · exact strengthen h1_17_19 (by decide +kernel)
    · apply excludesCube_split _ _ 236
      · exact strengthen h1_17_20 (by decide +kernel)
      · apply excludesCube_split _ _ 234
        · exact strengthen h1_17_21 (by decide +kernel)
        · apply excludesCube_split _ _ 232
          · exact strengthen h1_17_22 (by decide +kernel)
          · apply excludesCube_split _ _ 230
            · exact strengthen h1_17_23 (by decide +kernel)
            · apply excludesCube_split _ _ 228
              · exact strengthen h1_17_24 (by decide +kernel)
              · apply excludesCube_split _ _ 226
                · exact strengthen h1_17_25 (by decide +kernel)
                · apply excludesCube_split _ _ 224
                  · exact strengthen h1_17_26 (by decide +kernel)
                  · apply excludesCube_split _ _ 222
                    · exact strengthen h1_17_27 (by decide +kernel)
                    · apply excludesCube_split _ _ 220
                      · exact strengthen h1_17_28 (by decide +kernel)
                      · apply excludesCube_split _ _ 218
                        · exact strengthen h1_17_29 (by decide +kernel)
                        · apply excludesCube_split _ _ 216
                          · exact strengthen h1_17_30 (by decide +kernel)
                          · apply excludesCube_split _ _ 214
                            · exact strengthen h1_17_31 (by decide +kernel)
                            · apply excludesCube_split _ _ 212
                              · exact strengthen h1_17_32 (by decide +kernel)
                              · apply excludesCube_split _ _ 210
                                · exact strengthen h1_17_33 (by decide +kernel)
                                · apply excludesCube_split _ _ 208
                                  · exact strengthen h1_17_34 (by decide +kernel)
                                  · exact strengthen rupEnd1_17 (by decide +kernel)

def allBlue1 : List (Literal Nat) := [(240, false), (242, false), (244, false), (246, false), (248, false), (250, false), (252, false), (254, false), (256, false), (258, false), (260, false), (262, false), (264, false), (266, false), (268, false), (270, false), (272, false)]

private def rowsEnd1 : List Sparse.Origin := [.guard (240, false), .guard (242, false), .guard (244, false), .guard (246, false), .guard (248, false), .guard (250, false), .guard (252, false), .guard (254, false), .guard (256, false), .guard (258, false), .guard (260, false), .guard (262, false), .guard (264, false), .guard (266, false), .guard (268, false), .guard (270, false), .guard (272, false), .blue 1 240]
private theorem rupEnd1 : ExcludesCube counterexampleCNF allBlue1 :=
  Sparse.exclude rowsEnd1 allBlue1 [([], (List.range rowsEnd1.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

private theorem split1
    (h1_2 : ExcludesCube counterexampleCNF g1_2)
    (h1_3 : ExcludesCube counterexampleCNF g1_3)
    (h1_4 : ExcludesCube counterexampleCNF g1_4)
    (h1_5 : ExcludesCube counterexampleCNF g1_5)
    (h1_6 : ExcludesCube counterexampleCNF g1_6)
    (h1_7 : ExcludesCube counterexampleCNF g1_7)
    (h1_8 : ExcludesCube counterexampleCNF g1_8)
    (h1_9 : ExcludesCube counterexampleCNF g1_9)
    (h1_10 : ExcludesCube counterexampleCNF g1_10)
    (h1_11 : ExcludesCube counterexampleCNF g1_11)
    (h1_12 : ExcludesCube counterexampleCNF g1_12)
    (h1_13 : ExcludesCube counterexampleCNF g1_13)
    (h1_14 : ExcludesCube counterexampleCNF g1_14)
    (h1_15 : ExcludesCube counterexampleCNF g1_15)
    (h1_16 : ExcludesCube counterexampleCNF g1_16)
    (h1_17 : ExcludesCube counterexampleCNF g1_17)
    (h1_18 : ExcludesCube counterexampleCNF g1_18) :
    ExcludesCube counterexampleCNF g1 := by
  apply excludesCube_split _ _ 272
  · exact strengthen h1_2 (by decide +kernel)
  · apply excludesCube_split _ _ 270
    · exact strengthen h1_3 (by decide +kernel)
    · apply excludesCube_split _ _ 268
      · exact strengthen h1_4 (by decide +kernel)
      · apply excludesCube_split _ _ 266
        · exact strengthen h1_5 (by decide +kernel)
        · apply excludesCube_split _ _ 264
          · exact strengthen h1_6 (by decide +kernel)
          · apply excludesCube_split _ _ 262
            · exact strengthen h1_7 (by decide +kernel)
            · apply excludesCube_split _ _ 260
              · exact strengthen h1_8 (by decide +kernel)
              · apply excludesCube_split _ _ 258
                · exact strengthen h1_9 (by decide +kernel)
                · apply excludesCube_split _ _ 256
                  · exact strengthen h1_10 (by decide +kernel)
                  · apply excludesCube_split _ _ 254
                    · exact strengthen h1_11 (by decide +kernel)
                    · apply excludesCube_split _ _ 252
                      · exact strengthen h1_12 (by decide +kernel)
                      · apply excludesCube_split _ _ 250
                        · exact strengthen h1_13 (by decide +kernel)
                        · apply excludesCube_split _ _ 248
                          · exact strengthen h1_14 (by decide +kernel)
                          · apply excludesCube_split _ _ 246
                            · exact strengthen h1_15 (by decide +kernel)
                            · apply excludesCube_split _ _ 244
                              · exact strengthen h1_16 (by decide +kernel)
                              · apply excludesCube_split _ _ 242
                                · exact strengthen h1_17 (by decide +kernel)
                                · apply excludesCube_split _ _ 240
                                  · exact strengthen h1_18 (by decide +kernel)
                                  · exact strengthen rupEnd1 (by decide +kernel)

theorem fromAllThirty
    (h1_17_18 : ExcludesCube counterexampleCNF g1_17_18)
    (h1_17_19 : ExcludesCube counterexampleCNF g1_17_19)
    (h1_17_20 : ExcludesCube counterexampleCNF g1_17_20)
    (h1_17_21 : ExcludesCube counterexampleCNF g1_17_21)
    (h1_17_22 : ExcludesCube counterexampleCNF g1_17_22)
    (h1_17_23 : ExcludesCube counterexampleCNF g1_17_23)
    (h1_17_24 : ExcludesCube counterexampleCNF g1_17_24)
    (h1_17_25 : ExcludesCube counterexampleCNF g1_17_25)
    (h1_17_26 : ExcludesCube counterexampleCNF g1_17_26)
    (h1_17_27 : ExcludesCube counterexampleCNF g1_17_27)
    (h1_17_28 : ExcludesCube counterexampleCNF g1_17_28)
    (h1_17_29 : ExcludesCube counterexampleCNF g1_17_29)
    (h1_17_30 : ExcludesCube counterexampleCNF g1_17_30)
    (h1_17_31 : ExcludesCube counterexampleCNF g1_17_31)
    (h1_17_32 : ExcludesCube counterexampleCNF g1_17_32)
    (h1_18_19 : ExcludesCube counterexampleCNF g1_18_19)
    (h1_18_20 : ExcludesCube counterexampleCNF g1_18_20)
    (h1_18_21 : ExcludesCube counterexampleCNF g1_18_21)
    (h1_18_22 : ExcludesCube counterexampleCNF g1_18_22)
    (h1_18_23 : ExcludesCube counterexampleCNF g1_18_23)
    (h1_18_24 : ExcludesCube counterexampleCNF g1_18_24)
    (h1_18_25 : ExcludesCube counterexampleCNF g1_18_25)
    (h1_18_26 : ExcludesCube counterexampleCNF g1_18_26)
    (h1_18_27 : ExcludesCube counterexampleCNF g1_18_27)
    (h1_18_28 : ExcludesCube counterexampleCNF g1_18_28)
    (h1_18_29 : ExcludesCube counterexampleCNF g1_18_29)
    (h1_18_30 : ExcludesCube counterexampleCNF g1_18_30)
    (h1_18_31 : ExcludesCube counterexampleCNF g1_18_31)
    (h1_18_32 : ExcludesCube counterexampleCNF g1_18_32)
    (h1_18_33 : ExcludesCube counterexampleCNF g1_18_33) :
    ExcludesCube counterexampleCNF historicalGuard := by
  apply excludesCube_split _ _ 276
  · exact strengthen rupEndpoint (by decide +kernel)
  · exact strengthen (split1 rup1_2 rup1_3 rup1_4 rup1_5 rup1_6 rup1_7 rup1_8 rup1_9 rup1_10 rup1_11 rup1_12 rup1_13 rup1_14 rup1_15 rup1_16 (split1_17 h1_17_18 h1_17_19 h1_17_20 h1_17_21 h1_17_22 h1_17_23 h1_17_24 h1_17_25 h1_17_26 h1_17_27 h1_17_28 h1_17_29 h1_17_30 h1_17_31 h1_17_32 rup1_17_33 rup1_17_34) (split1_18 h1_18_19 h1_18_20 h1_18_21 h1_18_22 h1_18_23 h1_18_24 h1_18_25 h1_18_26 h1_18_27 h1_18_28 h1_18_29 h1_18_30 h1_18_31 h1_18_32 h1_18_33 rup1_18_34 rup1_18_35)) (by decide +kernel)

end Green17Bridge.FullHistorical1242
#print axioms Green17Bridge.FullHistorical1242.fromAllThirty
