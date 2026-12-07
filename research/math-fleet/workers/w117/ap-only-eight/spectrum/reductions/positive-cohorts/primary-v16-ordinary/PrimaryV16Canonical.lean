import V16UnitAssembly
import HistoricalCover

namespace W117PrimaryV16
open Green17Bridge Green17Bridge.Historical

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ids : List Nat := [261, 262, 264, 274, 333, 410, 413, 490, 491, 493, 612, 616, 685, 814, 816, 821, 952, 954, 1010, 1011, 1128, 1173, 1175, 1176, 1184, 1187, 1345, 1407, 1458, 1461, 1536, 1538, 1610, 1611, 1613, 1671, 1729, 1730, 1734, 1780, 1839, 1841, 1843, 1892, 1894, 1897, 1957, 2142]

theorem canonical (i : Nat) (hi : i ∈ ids) :
    ExcludesCube counterexampleCNF ((historicalTree.guards [])[i]!) := by
  have table : ids.all (fun k => V16UnitAssembly.guards.any (fun g =>
      g.all (fun l => ((historicalTree.guards [])[k]!).contains l))) = true := by
    decide +kernel
  have select := List.all_eq_true.mp table i hi
  obtain ⟨g,hg,sub⟩ := List.any_eq_true.mp select
  intro f good matched
  apply V16UnitAssembly.excludes g hg f good
  intro l hl
  exact matched l (by simpa using List.all_eq_true.mp sub l hl)

end W117PrimaryV16
#print axioms W117PrimaryV16.canonical
