module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut2_0

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_2_8_13 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 13 true (FrontierCachedGrid.build 618 [13,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_15 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 15 true (FrontierCachedGrid.build 618 [15,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,8,2,238,0])=true := by
  decide +kernel

theorem node_0_2_8 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 8 true (FrontierCachedGrid.build 618 [8,2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 8 true (FrontierCachedGrid.build 618 [8,2,238,0]) [13,15,17,19,21,23,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_8_13
  next => exact node_0_2_8_15
  next => exact node_0_2_8_17
  next => exact node_0_2_8_19
  next => exact node_0_2_8_21
  next => exact node_0_2_8_23
  next => exact node_0_2_8_25
  next => exact node_0_2_8_26
  next => exact node_0_2_8_27
  next => exact node_0_2_8_28
  next => exact node_0_2_8_29

theorem node_0_2_9_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 12 true (FrontierCachedGrid.build 618 [12,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_15 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 15 true (FrontierCachedGrid.build 618 [15,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,9,2,238,0])=true := by
  decide +kernel

theorem node_0_2_9 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 9 true (FrontierCachedGrid.build 618 [9,2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 9 true (FrontierCachedGrid.build 618 [9,2,238,0]) [12,15,17,19,21,22,24,26,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_9_12
  next => exact node_0_2_9_15
  next => exact node_0_2_9_17
  next => exact node_0_2_9_19
  next => exact node_0_2_9_21
  next => exact node_0_2_9_22
  next => exact node_0_2_9_24
  next => exact node_0_2_9_26
  next => exact node_0_2_9_28
  next => exact node_0_2_9_29

theorem node_0_2_10_13 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 13 true (FrontierCachedGrid.build 618 [13,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,10,2,238,0])=true := by
  decide +kernel

theorem node_0_2_10 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 10 true (FrontierCachedGrid.build 618 [10,2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 10 true (FrontierCachedGrid.build 618 [10,2,238,0]) [13,17,19,21,23,24,25,27,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_10_13
  next => exact node_0_2_10_17
  next => exact node_0_2_10_19
  next => exact node_0_2_10_21
  next => exact node_0_2_10_23
  next => exact node_0_2_10_24
  next => exact node_0_2_10_25
  next => exact node_0_2_10_27
  next => exact node_0_2_10_29

theorem node_0_2_11_14 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 14 true (FrontierCachedGrid.build 618 [14,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_16 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 16 true (FrontierCachedGrid.build 618 [16,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,11,2,238,0])=true := by
  decide +kernel

theorem node_0_2_11 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,2,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,2,238,0]) [14,16,17,19,21,23,25,26,27,28] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_2_11_14
  next => exact node_0_2_11_16
  next => exact node_0_2_11_17
  next => exact node_0_2_11_19
  next => exact node_0_2_11_21
  next => exact node_0_2_11_23
  next => exact node_0_2_11_25
  next => exact node_0_2_11_26
  next => exact node_0_2_11_27
  next => exact node_0_2_11_28

theorem node_0_2_12_15 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 15 true (FrontierCachedGrid.build 618 [15,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,12,2,238,0])=true := by
  decide +kernel

theorem node_0_2_12_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,12,2,238,0])=true := by
  decide +kernel

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_2_12_27
