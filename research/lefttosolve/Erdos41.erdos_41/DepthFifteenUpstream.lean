module
public import DepthFifteen
public import StructuralUpstream

@[expose] public section
namespace Erdos41.DepthFifteen

/-- The optimal 15-point witness satisfies the original formal-conjectures predicate. -/
theorem upstream_row_condition : NtupleCondition {n : ℕ | n ∈ row} 3 :=
  (Erdos41.list_B3_iff_upstream (fun n : ℕ => n ∈ row)).mp row_b3

end Erdos41.DepthFifteen
#print axioms Erdos41.DepthFifteen.upstream_row_condition
