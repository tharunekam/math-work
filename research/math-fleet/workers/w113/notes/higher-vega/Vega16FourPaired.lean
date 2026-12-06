import Vega16PairedControls

namespace Vega16PairedControls
set_option maxRecDepth 8000
set_option maxHeartbeats 0

def fourMasks : List Nat := [7,71,72,88]
def alwaysSatisfied : List (Nat × Nat × Bool) := [(0,1,false),(0,2,false),(1,3,true),(5,7,true)]
def coreCycles : List (List (Nat × Nat × Bool)) :=
  (([0,1,2] : List Nat).flatMap fun i => ([5,7] : List Nat).map fun j =>
    [(i,4,true),(4,j,decide (j = 7)),(min j 6,max j 6,decide (j = 5)),(i,6,true)])

theorem four_exact_controls :
    fourMasks.length = 4 ∧ signedEdges.all (fun e =>
      (fourMasks.filter (fun m => frustrated m e)).length ==
        (if alwaysSatisfied.contains e then 0 else 1)) = true := by decide

theorem six_obstructing_cycles :
    coreCycles.length = 6 ∧ coreCycles.all (fun es =>
      decide (es.length = 4) && es.all (fun e => signedEdges.contains e)
      && (List.range 128).all (fun m => es.any (frustrated m))) = true ∧
    signedEdges.all (fun e => (coreCycles.any (fun es => es.contains e)) == !(alwaysSatisfied.contains e)) = true := by decide

#print axioms four_exact_controls
#print axioms six_obstructing_cycles
end Vega16PairedControls
