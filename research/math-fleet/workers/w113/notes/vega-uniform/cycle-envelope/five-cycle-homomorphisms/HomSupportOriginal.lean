import HomSupportKernel
import CyclicFibrePhysical
import Batteries.Tactic.OpenPrivate

open W113Vega13
namespace VegaHomSupports.Physical
open VegaC00Primitive
open VegaCyclicFibres
open VegaCyclicFibres.Physical
open private registered_graph from CyclicFibrePhysical

/-- Each recorded map preserves every original edge supported on its face. -/
theorem original_forward {r : Record} (mem : r∈VegaHomSupports.supports)
    (w : Vertex → ℝ) (within : ∀ v, w v≠0 → bit r.1 (FlatVega.flatten v).val=true)
    (v q : Vertex) (hv : w v≠0) (hq : w q≠0) (e : Adj v q) :
    VegaBalancedCollapse.cycleAdj (fiberMap r v) (fiberMap r q) := by
  have native := (registered_graph _ _).mpr ((FlatVega.graph_agrees v q).mp e)
  have image := edge_forward mem _ _ (within v hv) (within q hq) native
  simpa only [cycleTest,decide_eq_true_eq,VegaBalancedCollapse.cycleAdj,fiberMap] using image

end VegaHomSupports.Physical
#print axioms VegaHomSupports.Physical.original_forward
