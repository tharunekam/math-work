import SparseCore
import CaseTree

namespace Green17Bridge.Checked1694
set_option maxRecDepth 300000
set_option maxHeartbeats 0

private theorem strengthen {small large : List (Literal Nat)}
    (h : ExcludesCube counterexampleCNF small)
    (mem : small.all (fun l => large.contains l) = true) : ExcludesCube counterexampleCNF large := by
  intro f hf hm
  apply h f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp mem l hl)


def originalGuard : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true)]
def g210 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, true)]
def g162 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, true)]
def g186 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, true)]
def g234 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, true)]
def g154 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, true)]
def g218 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, false), (217, true)]
def g178 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, false), (217, false), (177, true)]
def g146 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, false), (217, false), (177, false), (145, true)]
def g170 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, false), (217, false), (177, false), (145, false), (169, true)]

private def exhaustedGuard : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, false), (249, false), (251, false), (253, true), (236, false), (235, false), (239, true), (196, false), (201, false), (206, false), (216, true), (209, false), (161, false), (185, false), (233, false), (153, false), (217, false), (177, false), (145, false), (169, false)]
private def usedRows : List Sparse.Origin := [.guard (261, false), .guard (262, false), .guard (263, false), .guard (264, false), .guard (265, false), .guard (266, false), .guard (267, false), .guard (268, false), .guard (269, false), .guard (270, false), .guard (271, false), .guard (272, false), .guard (273, false), .guard (274, false), .guard (275, true), .guard (258, true), .guard (245, false), .guard (243, false), .guard (247, false), .guard (249, false), .guard (251, false), .guard (253, true), .guard (236, false), .guard (235, false), .guard (239, true), .guard (196, false), .guard (201, false), .guard (206, false), .guard (216, true), .guard (209, false), .guard (161, false), .guard (185, false), .guard (233, false), .guard (153, false), .guard (217, false), .guard (177, false), .guard (145, false), .guard (169, false), .red 22 193, .red 13 225, .red 16 241, .red 17 239, .blue 7 145]
private theorem exhausted : ExcludesCube counterexampleCNF exhaustedGuard :=
  Sparse.exclude usedRows exhaustedGuard [([], (List.range usedRows.length).map (· + 1))]
    (by decide +kernel) (by decide +kernel)

theorem join
    (h210 : ExcludesCube counterexampleCNF g210)
    (h162 : ExcludesCube counterexampleCNF g162)
    (h186 : ExcludesCube counterexampleCNF g186)
    (h234 : ExcludesCube counterexampleCNF g234)
    (h154 : ExcludesCube counterexampleCNF g154)
    (h218 : ExcludesCube counterexampleCNF g218)
    (h178 : ExcludesCube counterexampleCNF g178)
    (h146 : ExcludesCube counterexampleCNF g146)
    (h170 : ExcludesCube counterexampleCNF g170) :
    ExcludesCube counterexampleCNF originalGuard := by
  apply excludesCube_split _ _ 209
  · exact strengthen h210 (by decide +kernel)
  · apply excludesCube_split _ _ 161
    · exact strengthen h162 (by decide +kernel)
    · apply excludesCube_split _ _ 185
      · exact strengthen h186 (by decide +kernel)
      · apply excludesCube_split _ _ 233
        · exact strengthen h234 (by decide +kernel)
        · apply excludesCube_split _ _ 153
          · exact strengthen h154 (by decide +kernel)
          · apply excludesCube_split _ _ 217
            · exact strengthen h218 (by decide +kernel)
            · apply excludesCube_split _ _ 177
              · exact strengthen h178 (by decide +kernel)
              · apply excludesCube_split _ _ 145
                · exact strengthen h146 (by decide +kernel)
                · apply excludesCube_split _ _ 169
                  · exact strengthen h170 (by decide +kernel)
                  · exact strengthen exhausted (by decide +kernel)

end Green17Bridge.Checked1694
#print axioms Green17Bridge.Checked1694.join
