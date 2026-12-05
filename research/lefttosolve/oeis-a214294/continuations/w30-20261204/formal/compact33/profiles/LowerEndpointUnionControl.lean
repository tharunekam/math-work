import LowerEndpointUnion
import LowerEndpointControl
import LowerBandSharedControl

namespace CapDP.LowerEndpoint.UnionControl

private def t : Access := fun n d =>
  if n=2 ∧ d=3 then 32 else if n=3 ∧ d=3 then 35 else 0

theorem lower_cost : rootIncludes t 8 1 96 64=true := by decide
theorem raised_cost : rootIncludes t 8 1 64 96=false := by decide
theorem removed_word : rootIncludes t 8 1 64 0=false := by decide
theorem cap_pruned : rootIncludes t 2 1 96 0=true := by decide
theorem same_node : rootIncludes t 8 1 67 64=true := by decide
theorem same_node_raise : rootIncludes t 8 1 64 67=false := by decide
theorem union_all : ([64,96] : List Nat).all (fun r => rootIncludes t 8 1 r 64)=true := by decide
theorem union_missing : ([64,96] : List Nat).all (fun r => rootIncludes t 8 1 r 96)=false := by decide

end CapDP.LowerEndpoint.UnionControl
