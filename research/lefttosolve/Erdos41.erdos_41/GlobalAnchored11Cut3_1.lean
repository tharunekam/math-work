module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut3_0

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_3_4_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,4,3,238,0])=true := by
  decide +kernel

theorem node_0_3_4 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 4 true (FrontierCachedGrid.build 618 [4,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 4 true (FrontierCachedGrid.build 618 [4,3,238,0]) [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_4_13
  next => exact node_0_3_4_14
  next => exact node_0_3_4_15
  next => exact node_0_3_4_16
  next => exact node_0_3_4_17
  next => exact node_0_3_4_18
  next => exact node_0_3_4_19
  next => exact node_0_3_4_20
  next => exact node_0_3_4_21
  next => exact node_0_3_4_22
  next => exact node_0_3_4_23
  next => exact node_0_3_4_24
  next => exact node_0_3_4_25
  next => exact node_0_3_4_26
  next => exact node_0_3_4_27
  next => exact node_0_3_4_28
  next => exact node_0_3_4_29

theorem node_0_3_5_14 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 14 true (FrontierCachedGrid.build 618 [14,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_16 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 16 true (FrontierCachedGrid.build 618 [16,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_18 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 18 true (FrontierCachedGrid.build 618 [18,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,5,3,238,0])=true := by
  decide +kernel

theorem node_0_3_5 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 5 true (FrontierCachedGrid.build 618 [5,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 5 true (FrontierCachedGrid.build 618 [5,3,238,0]) [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_5_14
  next => exact node_0_3_5_16
  next => exact node_0_3_5_17
  next => exact node_0_3_5_18
  next => exact node_0_3_5_19
  next => exact node_0_3_5_20
  next => exact node_0_3_5_21
  next => exact node_0_3_5_22
  next => exact node_0_3_5_23
  next => exact node_0_3_5_24
  next => exact node_0_3_5_25
  next => exact node_0_3_5_26
  next => exact node_0_3_5_27
  next => exact node_0_3_5_28
  next => exact node_0_3_5_29

theorem node_0_3_7_12_32 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 32 true (FrontierCachedGrid.build 618 [32,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_34 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 34 true (FrontierCachedGrid.build 618 [34,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_35 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 35 true (FrontierCachedGrid.build 618 [35,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_37 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 37 true (FrontierCachedGrid.build 618 [37,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_38 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 38 true (FrontierCachedGrid.build 618 [38,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_39 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 39 true (FrontierCachedGrid.build 618 [39,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_40 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 40 true (FrontierCachedGrid.build 618 [40,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_41 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 41 true (FrontierCachedGrid.build 618 [41,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_42 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 42 true (FrontierCachedGrid.build 618 [42,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_43 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 43 true (FrontierCachedGrid.build 618 [43,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_44 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 44 true (FrontierCachedGrid.build 618 [44,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_45 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 45 true (FrontierCachedGrid.build 618 [45,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_46 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 46 true (FrontierCachedGrid.build 618 [46,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_47 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 47 true (FrontierCachedGrid.build 618 [47,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_48 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 48 true (FrontierCachedGrid.build 618 [48,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_49 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 49 true (FrontierCachedGrid.build 618 [49,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_50 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 50 true (FrontierCachedGrid.build 618 [50,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_51 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 51 true (FrontierCachedGrid.build 618 [51,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_52 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 52 true (FrontierCachedGrid.build 618 [52,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_53 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 53 true (FrontierCachedGrid.build 618 [53,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_54 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 54 true (FrontierCachedGrid.build 618 [54,12,7,3,238,0])=true := by
  decide +kernel

theorem node_0_3_7_12_55 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 55 true (FrontierCachedGrid.build 618 [55,12,7,3,238,0])=true := by
  decide +kernel

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_3_7_12_55
