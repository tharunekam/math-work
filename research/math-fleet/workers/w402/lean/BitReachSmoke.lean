import BitParallelReach

namespace W402.BitParallelReach

private def alternatives : Array (List Nat) := #[[1,4], [0,2], [1,3], [2,5], [0,5], [3,4]]

theorem chosen_first_path : search (prepare alternatives 0 2) 0 3 2 = some [0,1,2,3] := by
  decide +kernel

theorem no_repeated_vertex : search (prepare alternatives 0 7) 0 3 7 = none := by
  decide +kernel

private def farEnds : Array (List Nat) :=
  ((List.range 21).map (fun i => if i = 0 then [20] else if i = 20 then [0] else [])).toArray

theorem all_adjacency_lanes :
    (List.range 21).all (fun i =>
      step (matrix farEnds) (1 <<< i) == (if i = 0 then 1048576 else if i = 20 then 1 else 0)) = true := by
  decide +kernel

theorem complete_frontier :
    step (matrix farEnds) 2097151 = 1048577 := by decide +kernel

#print axioms chosen_first_path
#print axioms no_repeated_vertex
#print axioms all_adjacency_lanes
#print axioms complete_frontier

end W402.BitParallelReach
