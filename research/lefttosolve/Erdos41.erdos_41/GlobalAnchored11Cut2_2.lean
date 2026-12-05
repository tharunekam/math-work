module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut2_1

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_2_12_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,2,238,0]) [15,19,21,23,25,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_12_15
  next => exact node_0_2_12_19
  next => exact node_0_2_12_21
  next => exact node_0_2_12_23
  next => exact node_0_2_12_25
  next => exact node_0_2_12_27
  next => exact node_0_2_12_28
  next => exact node_0_2_12_29

theorem node_0_2 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [7,29,38,55,144,238,311,451,607] 2 2 true (FrontierCachedGrid.build 618 [2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 7 [29,38,55,144,238,311,451,607] 2 2 true (FrontierCachedGrid.build 618 [2,238,0]) [5,7,8,9,10,11,12] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_5
  next => exact node_0_2_7
  next => exact node_0_2_8
  next => exact node_0_2_9
  next => exact node_0_2_10
  next => exact node_0_2_11
  next => exact node_0_2_12

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_2
