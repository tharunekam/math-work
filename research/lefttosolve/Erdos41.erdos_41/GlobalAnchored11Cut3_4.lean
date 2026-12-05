module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut3_3

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_3_12_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,3,238,0]) [13,14,16,17,19,20,22,23,25,26,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_12_13
  next => exact node_0_3_12_14
  next => exact node_0_3_12_16
  next => exact node_0_3_12_17
  next => exact node_0_3_12_19
  next => exact node_0_3_12_20
  next => exact node_0_3_12_22
  next => exact node_0_3_12_23
  next => exact node_0_3_12_25
  next => exact node_0_3_12_26
  next => exact node_0_3_12_28
  next => exact node_0_3_12_29

theorem node_0_3 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [7,29,38,55,144,238,311,451,607] 2 3 true (FrontierCachedGrid.build 618 [3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 7 [29,38,55,144,238,311,451,607] 2 3 true (FrontierCachedGrid.build 618 [3,238,0]) [4,5,7,8,10,11,12] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_4
  next => exact node_0_3_5
  next => exact node_0_3_7
  next => exact node_0_3_8
  next => exact node_0_3_10
  next => exact node_0_3_11
  next => exact node_0_3_12

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_3
