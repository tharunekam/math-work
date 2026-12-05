module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut1_3

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_1_11_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,11,1,238,0])=true := by
  decide +kernel

theorem node_0_1_11_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,11,1,238,0])=true := by
  decide +kernel

theorem node_0_1_11_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,11,1,238,0])=true := by
  decide +kernel

theorem node_0_1_11 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,1,238,0]) [14,15,17,18,19,24,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_11_14
  next => exact node_0_1_11_15
  next => exact node_0_1_11_17
  next => exact node_0_1_11_18
  next => exact node_0_1_11_19
  next => exact node_0_1_11_24
  next => exact node_0_1_11_25
  next => exact node_0_1_11_26
  next => exact node_0_1_11_27
  next => exact node_0_1_11_28
  next => exact node_0_1_11_29

theorem node_0_1_12_15 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 15 true (FrontierCachedGrid.build 618 [15,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_16 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 16 true (FrontierCachedGrid.build 618 [16,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,12,1,238,0])=true := by
  decide +kernel

theorem node_0_1_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 12 true (FrontierCachedGrid.build 618 [12,1,238,0]) [15,16,17,19,20,21,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_12_15
  next => exact node_0_1_12_16
  next => exact node_0_1_12_17
  next => exact node_0_1_12_19
  next => exact node_0_1_12_20
  next => exact node_0_1_12_21
  next => exact node_0_1_12_26
  next => exact node_0_1_12_27
  next => exact node_0_1_12_28
  next => exact node_0_1_12_29

theorem node_0_1 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [7,29,38,55,144,238,311,451,607] 2 1 false (FrontierCachedGrid.build 618 [1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 7 [29,38,55,144,238,311,451,607] 2 1 false (FrontierCachedGrid.build 618 [1,238,0]) [4,5,6,7,8,9,10,11,12] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_4
  next => exact node_0_1_5
  next => exact node_0_1_6
  next => exact node_0_1_7
  next => exact node_0_1_8
  next => exact node_0_1_9
  next => exact node_0_1_10
  next => exact node_0_1_11
  next => exact node_0_1_12

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_1
