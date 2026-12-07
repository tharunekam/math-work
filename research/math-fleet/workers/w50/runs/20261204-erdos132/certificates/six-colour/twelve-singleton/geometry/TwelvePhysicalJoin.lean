import TwelvePointwiseCharts
import TwelveSingletonComplete

namespace Erdos132.TwelveSingleton
open Finset
open OMA.S_erdos_132 (rareDistances)

/-- Any physical gluing of two of the 123 eleven-site cards along the indicated
common ten-site chart has exactly four canonical rare distances. -/
theorem catalogue_physical_join {c d : Card} (hc : c∈inputs) (hd : d∈inputs) {i j : Fin 7}
    (same : face c i.val=face d j.val) {f : Fin 12 ↪ Site} {value : Nat → ℝ}
    (separate : Set.InjOn value (↑(range 6) : Set Nat))
    (common : Reads f value commonEdges (coreHues (face c i.val)))
    (left : Reads f value spokes10 (profile c i.val))
    (right : Reads f value spokes11 (profile d j.val))
    (singleton : dist (f 10) (f 11)=value 5) : (rareDistances (physicalSites f)).card=4 :=
  canonical_join_at_edges forwardChecked reverseChecked hc hd same separate common left right singleton

end Erdos132.TwelveSingleton
#print axioms Erdos132.TwelveSingleton.catalogue_physical_join
