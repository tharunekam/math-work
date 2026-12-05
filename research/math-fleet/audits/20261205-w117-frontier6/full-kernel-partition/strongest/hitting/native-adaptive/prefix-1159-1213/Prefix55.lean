import HistoricalCover

namespace Green17Bridge.Prefix1159To1213

open Green17Bridge.Historical

/-- Signed DIMACS prefixes are written here using the canonical zero-based Lean coordinates. -/
def parentGuard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, true), (222, false)]

def sixRedGuard : List (Literal Nat) := [(214, true), (225, true), (239, true), (248, true), (261, true), (265, true)]

def red228Guard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, true), (222, false), (225, false), (227, true)]

def red229Guard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, true), (222, false), (225, false), (227, false), (228, true)]

def blue229Guard : List (Literal Nat) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, false), (256, false), (262, false), (265, true), (214, true), (233, false), (237, false), (239, true), (222, false), (225, false), (227, false), (228, false)]

private theorem strengthen {source target : List (Literal Nat)}
    (h : ExcludesCube counterexampleCNF source)
    (included : source.all (fun lit => target.contains lit) = true) :
    ExcludesCube counterexampleCNF target := by
  intro f hf hm
  apply h f hf
  intro lit hlit
  exact hm lit (by simpa using List.all_eq_true.mp included lit hlit)

/-- Three Boolean distinctions join the four source exclusions at their common signed ancestor. -/
theorem join (hsix : ExcludesCube counterexampleCNF sixRedGuard)
    (h228 : ExcludesCube counterexampleCNF red228Guard)
    (h229 : ExcludesCube counterexampleCNF red229Guard)
    (hblue : ExcludesCube counterexampleCNF blue229Guard) :
    ExcludesCube counterexampleCNF parentGuard := by
  apply excludesCube_split _ _ 225
  · exact strengthen hsix (by decide +kernel)
  · apply excludesCube_split _ _ 227
    · exact strengthen h228 (by decide +kernel)
    · apply excludesCube_split _ _ 228
      · exact strengthen h229 (by decide +kernel)
      · exact strengthen hblue (by decide +kernel)

/-- A checked parent applies to each canonical historical terminal containing its signed literals. -/
theorem terminal_of_parent (h : ExcludesCube counterexampleCNF parentGuard) (n : Nat)
    (included : parentGuard.all (fun lit => ((historicalTree.guards [])[n]!).contains lit) = true) :
    ExcludesCube counterexampleCNF ((historicalTree.guards [])[n]!) := strengthen h included

end Green17Bridge.Prefix1159To1213

#print axioms Green17Bridge.Prefix1159To1213.join
