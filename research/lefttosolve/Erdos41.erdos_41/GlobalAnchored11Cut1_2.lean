module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut1_1

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_1_7_17 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 17 true (FrontierCachedGrid.build 618 [17,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_18 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 18 true (FrontierCachedGrid.build 618 [18,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 false (FrontierCachedGrid.build 618 [29,7,1,238,0])=true := by
  decide +kernel

theorem node_0_1_7 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 7 false (FrontierCachedGrid.build 618 [7,1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 7 false (FrontierCachedGrid.build 618 [7,1,238,0]) [11,16,17,18,22,23,24,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_7_11
  next => exact node_0_1_7_16
  next => exact node_0_1_7_17
  next => exact node_0_1_7_18
  next => exact node_0_1_7_22
  next => exact node_0_1_7_23
  next => exact node_0_1_7_24
  next => exact node_0_1_7_25
  next => exact node_0_1_7_26
  next => exact node_0_1_7_27
  next => exact node_0_1_7_28
  next => exact node_0_1_7_29

theorem node_0_1_8_11_34 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 34 true (FrontierCachedGrid.build 618 [34,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_35 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 35 true (FrontierCachedGrid.build 618 [35,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_36 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 36 true (FrontierCachedGrid.build 618 [36,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_37 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 37 true (FrontierCachedGrid.build 618 [37,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_38 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 38 true (FrontierCachedGrid.build 618 [38,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_39 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 39 true (FrontierCachedGrid.build 618 [39,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_40 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 40 true (FrontierCachedGrid.build 618 [40,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_41 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 41 true (FrontierCachedGrid.build 618 [41,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_42 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 42 true (FrontierCachedGrid.build 618 [42,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_43 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 43 true (FrontierCachedGrid.build 618 [43,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_44 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 44 true (FrontierCachedGrid.build 618 [44,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_45 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 45 true (FrontierCachedGrid.build 618 [45,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_46 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 46 true (FrontierCachedGrid.build 618 [46,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_47 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 47 true (FrontierCachedGrid.build 618 [47,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_48 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 48 true (FrontierCachedGrid.build 618 [48,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_49 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 49 true (FrontierCachedGrid.build 618 [49,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_50 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 50 true (FrontierCachedGrid.build 618 [50,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_51 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 51 true (FrontierCachedGrid.build 618 [51,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_52 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 52 true (FrontierCachedGrid.build 618 [52,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_53 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 53 true (FrontierCachedGrid.build 618 [53,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_54 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 54 true (FrontierCachedGrid.build 618 [54,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_55 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 55 true (FrontierCachedGrid.build 618 [55,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_56 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 56 true (FrontierCachedGrid.build 618 [56,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_57 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 57 true (FrontierCachedGrid.build 618 [57,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11_58 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 58 true (FrontierCachedGrid.build 618 [58,11,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_11 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 11 true (FrontierCachedGrid.build 618 [11,8,1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 38 [55,144,238,311,451,607] 4 11 true (FrontierCachedGrid.build 618 [11,8,1,238,0]) [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_8_11_34
  next => exact node_0_1_8_11_35
  next => exact node_0_1_8_11_36
  next => exact node_0_1_8_11_37
  next => exact node_0_1_8_11_38
  next => exact node_0_1_8_11_39
  next => exact node_0_1_8_11_40
  next => exact node_0_1_8_11_41
  next => exact node_0_1_8_11_42
  next => exact node_0_1_8_11_43
  next => exact node_0_1_8_11_44
  next => exact node_0_1_8_11_45
  next => exact node_0_1_8_11_46
  next => exact node_0_1_8_11_47
  next => exact node_0_1_8_11_48
  next => exact node_0_1_8_11_49
  next => exact node_0_1_8_11_50
  next => exact node_0_1_8_11_51
  next => exact node_0_1_8_11_52
  next => exact node_0_1_8_11_53
  next => exact node_0_1_8_11_54
  next => exact node_0_1_8_11_55
  next => exact node_0_1_8_11_56
  next => exact node_0_1_8_11_57
  next => exact node_0_1_8_11_58

theorem node_0_1_8_13 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 13 true (FrontierCachedGrid.build 618 [13,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_18 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 18 true (FrontierCachedGrid.build 618 [18,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_27 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 27 true (FrontierCachedGrid.build 618 [27,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,8,1,238,0])=true := by
  decide +kernel

theorem node_0_1_8 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 8 true (FrontierCachedGrid.build 618 [8,1,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 8 true (FrontierCachedGrid.build 618 [8,1,238,0]) [11,13,18,19,20,21,25,26,27,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_1_8_11
  next => exact node_0_1_8_13
  next => exact node_0_1_8_18
  next => exact node_0_1_8_19
  next => exact node_0_1_8_20
  next => exact node_0_1_8_21
  next => exact node_0_1_8_25
  next => exact node_0_1_8_26
  next => exact node_0_1_8_27
  next => exact node_0_1_8_28
  next => exact node_0_1_8_29

theorem node_0_1_9_12_37 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 37 true (FrontierCachedGrid.build 618 [37,12,9,1,238,0])=true := by
  decide +kernel

theorem node_0_1_9_12_38 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 38 true (FrontierCachedGrid.build 618 [38,12,9,1,238,0])=true := by
  decide +kernel

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_1_9_12_38
