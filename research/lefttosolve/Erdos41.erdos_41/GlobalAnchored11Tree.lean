module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut1_4
public import GlobalAnchored11Cut2_2
public import GlobalAnchored11Cut3_4

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [1,7,29,38,55,144,238,311,451,607] 1 0 false (FrontierCachedGrid.build 618 [238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 1 [7,29,38,55,144,238,311,451,607] 1 0 false (FrontierCachedGrid.build 618 [238,0]) [1,2,3] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  next => exact node_0_1
  next => exact node_0_2
  next => exact node_0_3

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0
