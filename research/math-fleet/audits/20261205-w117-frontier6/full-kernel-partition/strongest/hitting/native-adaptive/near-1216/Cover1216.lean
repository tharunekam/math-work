import HistoricalCover
import SparseCore

namespace Green17Bridge.Cover1216
open Green17Bridge.Historical
set_option maxRecDepth 300000
set_option maxHeartbeats 0

def parentGuard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true)]

def guard256 : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true), (255, true)]

def guard246 : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true), (255, false), (245, true)]

def guard252 : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true), (255, false), (245, false), (251, true)]

def guard250 : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true), (255, false), (245, false), (251, false), (249, true)]

def finalGuard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, false), (243, false), (240, true), (255, false), (245, false), (251, false), (249, false)]

private def rows : List Sparse.Origin := [
  .guard (261, true),
  .guard (248, true),
  .guard (229, false),
  .guard (232, false),
  .guard (238, false),
  .guard (241, false),
  .guard (247, false),
  .guard (250, false),
  .guard (253, false),
  .guard (259, false),
  .guard (256, false),
  .guard (262, false),
  .guard (265, true),
  .guard (214, true),
  .guard (233, false),
  .guard (237, false),
  .guard (239, false),
  .guard (243, false),
  .guard (240, true),
  .guard (255, false),
  .guard (245, false),
  .guard (251, false),
  .guard (249, false),
  .red 12 214,
  .red 16 214,
  .red 12 235,
  .red 3 257,
  .blue 1 227]
private def trace : List RUP.Step := [([], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28])]

theorem finalNegative : ExcludesCube counterexampleCNF finalGuard :=
  Sparse.exclude rows finalGuard trace (by decide +kernel) (by decide +kernel)

private theorem strengthen {small large : List (Literal Nat)}
    (exc : ExcludesCube counterexampleCNF small)
    (present : small.all (fun l => large.contains l) = true) : ExcludesCube counterexampleCNF large := by
  intro f hf hm
  apply exc f hf
  intro l hl
  exact hm l (by simpa using List.all_eq_true.mp present l hl)

/-- The four original AP witnesses exclude the parent even after deleting its blue-237 literal. -/
theorem join (h256 : ExcludesCube counterexampleCNF guard256)
    (h246 : ExcludesCube counterexampleCNF guard246)
    (h252 : ExcludesCube counterexampleCNF guard252)
    (h250 : ExcludesCube counterexampleCNF guard250) : ExcludesCube counterexampleCNF parentGuard := by
  apply excludesCube_split _ _ 255
  · exact strengthen h256 (by decide +kernel)
  · apply excludesCube_split _ _ 245
    · exact strengthen h246 (by decide +kernel)
    · apply excludesCube_split _ _ 251
      · exact strengthen h252 (by decide +kernel)
      · apply excludesCube_split _ _ 249
        · exact strengthen h250 (by decide +kernel)
        · exact strengthen finalNegative (by decide +kernel)

theorem canonical (h256 : ExcludesCube counterexampleCNF guard256)
    (h246 : ExcludesCube counterexampleCNF guard246)
    (h252 : ExcludesCube counterexampleCNF guard252)
    (h250 : ExcludesCube counterexampleCNF guard250) :
    ExcludesCube counterexampleCNF ((historicalTree.guards [])[1216]!) :=
  strengthen (join h256 h246 h252 h250) (by decide +kernel)

end Green17Bridge.Cover1216
#print axioms Green17Bridge.Cover1216.finalNegative
#print axioms Green17Bridge.Cover1216.join
#print axioms Green17Bridge.Cover1216.canonical
