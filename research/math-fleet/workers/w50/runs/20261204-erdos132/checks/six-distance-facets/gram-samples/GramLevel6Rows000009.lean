import ReflectedGramCore

namespace Erdos132.SixColourFacets.GramLevel6Rows000009
open Erdos132.ReflectedPattern

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def rows : List (Nat × Nat × Certificate) := [(6, 6, { word := 0x16c2d1241000, scale := 1, factors := [(0, 0), (0, 0), (4, 0)], terms := [(0x5313210, [(1, -1)]), (0x5314210, [(1, 1)])] })]

theorem all_checked : rows.all (fun s => checked s.1 s.2.1 s.2.2) = true := by decide +kernel

end Erdos132.SixColourFacets.GramLevel6Rows000009
#print axioms Erdos132.SixColourFacets.GramLevel6Rows000009.all_checked
