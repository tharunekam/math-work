import HistoricalCover
import SparseCore

namespace Green17Bridge.Cover1443
open Green17Bridge.Historical
set_option maxRecDepth 300000
set_option maxHeartbeats 0

def parentGuard : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true)]

def guard210 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, true)]

def guard192 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, true)]

def guard2011 : List (Literal Nat) := [(275, true), (258, true), (247, true), (221, true), (185, true), (224, true), (200, true), (228, true)]

def guard2012 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, true), (228, false)]

def guard255 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, true)]

def guard1291 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, true), (228, true)]

def guard1292 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, true), (228, false)]

def guard138 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, false), (137, true)]

def guard156 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, false), (137, false), (155, true)]

def guard183 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, false), (137, false), (155, false), (182, true)]

def finalGuard : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, false), (247, true), (213, false), (221, true), (178, false), (171, false), (192, false), (185, true), (224, true), (209, false), (191, false), (200, false), (254, false), (128, false), (137, false), (155, false), (182, false)]

private def rows : List Sparse.Origin := [
  .guard (261, false),
  .guard (262, false),
  .guard (263, false),
  .guard (264, false),
  .guard (265, false),
  .guard (266, false),
  .guard (267, false),
  .guard (268, false),
  .guard (269, false),
  .guard (270, false),
  .guard (271, false),
  .guard (272, false),
  .guard (273, false),
  .guard (274, false),
  .guard (275, true),
  .guard (258, true),
  .guard (245, false),
  .guard (243, false),
  .guard (247, true),
  .guard (213, false),
  .guard (221, true),
  .guard (178, false),
  .guard (171, false),
  .guard (192, false),
  .guard (185, true),
  .guard (224, true),
  .guard (209, false),
  .guard (191, false),
  .guard (200, false),
  .guard (254, false),
  .guard (128, false),
  .guard (137, false),
  .guard (155, false),
  .guard (182, false),
  .red 38 146,
  .red 50 173,
  .red 2 218,
  .red 2 221,
  .red 10 236,
  .blue 8 128,
  .pair 56]
private def trace : List RUP.Step := [([], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41])]

theorem finalNegative : ExcludesCube counterexampleCNF finalGuard :=
  Sparse.exclude rows finalGuard trace (by decide +kernel) (by decide +kernel)

private theorem strengthen {small large : List (Literal Nat)}
    (exc : ExcludesCube counterexampleCNF small)
    (present : small.all (fun l => large.contains l) = true) : ExcludesCube counterexampleCNF large := by
  intro f hf hm
  apply exc f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp present l hl)

theorem join (h210 : ExcludesCube counterexampleCNF guard210)
    (h192 : ExcludesCube counterexampleCNF guard192)
    (h2011 : ExcludesCube counterexampleCNF guard2011)
    (h2012 : ExcludesCube counterexampleCNF guard2012)
    (h255 : ExcludesCube counterexampleCNF guard255)
    (h1291 : ExcludesCube counterexampleCNF guard1291)
    (h1292 : ExcludesCube counterexampleCNF guard1292)
    (h138 : ExcludesCube counterexampleCNF guard138)
    (h156 : ExcludesCube counterexampleCNF guard156)
    (h183 : ExcludesCube counterexampleCNF guard183) :
    ExcludesCube counterexampleCNF parentGuard := by
  apply excludesCube_split _ _ 209
  · exact strengthen h210 (by decide +kernel)
  · apply excludesCube_split _ _ 191
    · exact strengthen h192 (by decide +kernel)
    · apply excludesCube_split _ _ 200
      · apply excludesCube_split _ _ 228
        · exact strengthen h2011 (by decide +kernel)
        · exact strengthen h2012 (by decide +kernel)
      · apply excludesCube_split _ _ 254
        · exact strengthen h255 (by decide +kernel)
        · apply excludesCube_split _ _ 128
          · apply excludesCube_split _ _ 228
            · exact strengthen h1291 (by decide +kernel)
            · exact strengthen h1292 (by decide +kernel)
          · apply excludesCube_split _ _ 137
            · exact strengthen h138 (by decide +kernel)
            · apply excludesCube_split _ _ 155
              · exact strengthen h156 (by decide +kernel)
              · apply excludesCube_split _ _ 182
                · exact strengthen h183 (by decide +kernel)
                · exact strengthen finalNegative (by decide +kernel)

theorem canonical (h210 : ExcludesCube counterexampleCNF guard210)
    (h192 : ExcludesCube counterexampleCNF guard192)
    (h2011 : ExcludesCube counterexampleCNF guard2011)
    (h2012 : ExcludesCube counterexampleCNF guard2012)
    (h255 : ExcludesCube counterexampleCNF guard255)
    (h1291 : ExcludesCube counterexampleCNF guard1291)
    (h1292 : ExcludesCube counterexampleCNF guard1292)
    (h138 : ExcludesCube counterexampleCNF guard138)
    (h156 : ExcludesCube counterexampleCNF guard156)
    (h183 : ExcludesCube counterexampleCNF guard183) :
    ExcludesCube counterexampleCNF ((historicalTree.guards [])[1443]!) :=
  strengthen (join h210 h192 h2011 h2012 h255 h1291 h1292 h138 h156 h183) (by decide +kernel)

end Green17Bridge.Cover1443
#print axioms Green17Bridge.Cover1443.finalNegative
#print axioms Green17Bridge.Cover1443.join
#print axioms Green17Bridge.Cover1443.canonical
