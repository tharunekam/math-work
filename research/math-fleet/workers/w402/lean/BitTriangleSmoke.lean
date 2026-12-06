import BitTriangle

namespace W402.BitTriangle

private def oneEdge (n u v : Nat) : Bool :=
  let graph := 1 <<< (v*(v-1)/2+u)
  let rows := adjacency graph n
  (List.range n).all fun t =>
    neighbors rows t == (if t = u then [v] else if t = v then [u] else [])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem each_edge_position :
    (List.range 21).all (fun v => (List.range v).all (fun u => oneEdge 21 u v)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete_graph_positions :
    (List.range 21).all (fun u =>
      neighbors (adjacency ((1 <<< 210)-1) 21) u == (List.range 21).filter (fun v => v != u)) = true := by
  decide +kernel

#print axioms each_edge_position
#print axioms complete_graph_positions

end W402.BitTriangle
