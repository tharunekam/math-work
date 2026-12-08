import ReflectedGramCore

namespace Erdos132.SixColourFacets.GramLevel7Rows000577
open Erdos132.ReflectedPattern

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def rows : List (Nat × Nat × Certificate) := [(7, 6, { word := 0x434d543944688240, scale := 2, factors := [(2, 0), (2, 0), (0, 2)], terms := [(0x6216210, [(1, 1)]), (0x5435430, [(1, -1)])] })]

theorem all_checked : rows.all (fun s => checked s.1 s.2.1 s.2.2) = true := by decide +kernel

end Erdos132.SixColourFacets.GramLevel7Rows000577
#print axioms Erdos132.SixColourFacets.GramLevel7Rows000577.all_checked
