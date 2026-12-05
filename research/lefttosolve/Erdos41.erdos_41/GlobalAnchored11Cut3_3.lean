module
prelude
public import FrontierAnchoredSplit
public import GlobalAnchored11Cut3_2

@[expose] public section
namespace Erdos41.GlobalAnchored11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem node_0_3_10_11_57 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 57 true (FrontierCachedGrid.build 618 [57,11,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_11_58 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 58 true (FrontierCachedGrid.build 618 [58,11,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_11 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 11 true (FrontierCachedGrid.build 618 [11,10,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 38 [55,144,238,311,451,607] 4 11 true (FrontierCachedGrid.build 618 [11,10,3,238,0]) [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_10_11_34
  next => exact node_0_3_10_11_35
  next => exact node_0_3_10_11_36
  next => exact node_0_3_10_11_37
  next => exact node_0_3_10_11_38
  next => exact node_0_3_10_11_39
  next => exact node_0_3_10_11_40
  next => exact node_0_3_10_11_41
  next => exact node_0_3_10_11_42
  next => exact node_0_3_10_11_43
  next => exact node_0_3_10_11_44
  next => exact node_0_3_10_11_45
  next => exact node_0_3_10_11_46
  next => exact node_0_3_10_11_47
  next => exact node_0_3_10_11_48
  next => exact node_0_3_10_11_49
  next => exact node_0_3_10_11_50
  next => exact node_0_3_10_11_51
  next => exact node_0_3_10_11_52
  next => exact node_0_3_10_11_53
  next => exact node_0_3_10_11_54
  next => exact node_0_3_10_11_55
  next => exact node_0_3_10_11_56
  next => exact node_0_3_10_11_57
  next => exact node_0_3_10_11_58

theorem node_0_3_10_12_35 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 35 true (FrontierCachedGrid.build 618 [35,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_37 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 37 true (FrontierCachedGrid.build 618 [37,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_38 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 38 true (FrontierCachedGrid.build 618 [38,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_39 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 39 true (FrontierCachedGrid.build 618 [39,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_40 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 40 true (FrontierCachedGrid.build 618 [40,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_41 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 41 true (FrontierCachedGrid.build 618 [41,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_42 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 42 true (FrontierCachedGrid.build 618 [42,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_43 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 43 true (FrontierCachedGrid.build 618 [43,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_44 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 44 true (FrontierCachedGrid.build 618 [44,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_45 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 45 true (FrontierCachedGrid.build 618 [45,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_46 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 46 true (FrontierCachedGrid.build 618 [46,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_47 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 47 true (FrontierCachedGrid.build 618 [47,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_48 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 48 true (FrontierCachedGrid.build 618 [48,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_49 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 49 true (FrontierCachedGrid.build 618 [49,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_50 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 50 true (FrontierCachedGrid.build 618 [50,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_51 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 51 true (FrontierCachedGrid.build 618 [51,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_52 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 52 true (FrontierCachedGrid.build 618 [52,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_53 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 53 true (FrontierCachedGrid.build 618 [53,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_54 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 54 true (FrontierCachedGrid.build 618 [54,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_55 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 55 true (FrontierCachedGrid.build 618 [55,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_56 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 56 true (FrontierCachedGrid.build 618 [56,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_57 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 57 true (FrontierCachedGrid.build 618 [57,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12_58 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [55,144,238,311,451,607] 5 58 true (FrontierCachedGrid.build 618 [58,12,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 12 true (FrontierCachedGrid.build 618 [12,10,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 38 [55,144,238,311,451,607] 4 12 true (FrontierCachedGrid.build 618 [12,10,3,238,0]) [35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_10_12_35
  next => exact node_0_3_10_12_37
  next => exact node_0_3_10_12_38
  next => exact node_0_3_10_12_39
  next => exact node_0_3_10_12_40
  next => exact node_0_3_10_12_41
  next => exact node_0_3_10_12_42
  next => exact node_0_3_10_12_43
  next => exact node_0_3_10_12_44
  next => exact node_0_3_10_12_45
  next => exact node_0_3_10_12_46
  next => exact node_0_3_10_12_47
  next => exact node_0_3_10_12_48
  next => exact node_0_3_10_12_49
  next => exact node_0_3_10_12_50
  next => exact node_0_3_10_12_51
  next => exact node_0_3_10_12_52
  next => exact node_0_3_10_12_53
  next => exact node_0_3_10_12_54
  next => exact node_0_3_10_12_55
  next => exact node_0_3_10_12_56
  next => exact node_0_3_10_12_57
  next => exact node_0_3_10_12_58

theorem node_0_3_10_18 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 18 true (FrontierCachedGrid.build 618 [18,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_19 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 19 true (FrontierCachedGrid.build 618 [19,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_22 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 22 true (FrontierCachedGrid.build 618 [22,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_25 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 25 true (FrontierCachedGrid.build 618 [25,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,10,3,238,0])=true := by
  decide +kernel

theorem node_0_3_10 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 10 true (FrontierCachedGrid.build 618 [10,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 10 true (FrontierCachedGrid.build 618 [10,3,238,0]) [11,12,18,19,21,22,25,26,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_10_11
  next => exact node_0_3_10_12
  next => exact node_0_3_10_18
  next => exact node_0_3_10_19
  next => exact node_0_3_10_21
  next => exact node_0_3_10_22
  next => exact node_0_3_10_25
  next => exact node_0_3_10_26
  next => exact node_0_3_10_28
  next => exact node_0_3_10_29

theorem node_0_3_11_12 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 12 true (FrontierCachedGrid.build 618 [12,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_13 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 13 true (FrontierCachedGrid.build 618 [13,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_18 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 18 true (FrontierCachedGrid.build 618 [18,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_20 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 20 true (FrontierCachedGrid.build 618 [20,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_21 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 21 true (FrontierCachedGrid.build 618 [21,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_23 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 23 true (FrontierCachedGrid.build 618 [23,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_24 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 24 true (FrontierCachedGrid.build 618 [24,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_26 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 26 true (FrontierCachedGrid.build 618 [26,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_28 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 28 true (FrontierCachedGrid.build 618 [28,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11_29 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 29 true (FrontierCachedGrid.build 618 [29,11,3,238,0])=true := by
  decide +kernel

theorem node_0_3_11 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [29,38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,3,238,0])=true := by
  apply FrontierAnchoredSplit.children (fun i => 119*i^3/256) 618 238 8 29 [38,55,144,238,311,451,607] 3 11 true (FrontierCachedGrid.build 618 [11,3,238,0]) [12,13,18,20,21,23,24,26,28,29] (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact node_0_3_11_12
  next => exact node_0_3_11_13
  next => exact node_0_3_11_18
  next => exact node_0_3_11_20
  next => exact node_0_3_11_21
  next => exact node_0_3_11_23
  next => exact node_0_3_11_24
  next => exact node_0_3_11_26
  next => exact node_0_3_11_28
  next => exact node_0_3_11_29

theorem node_0_3_12_13 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 13 true (FrontierCachedGrid.build 618 [13,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_14 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 14 true (FrontierCachedGrid.build 618 [14,12,3,238,0])=true := by
  decide +kernel

theorem node_0_3_12_16 : FrontierAnchoredPath.run (fun i => 119*i^3/256) 618 238 8 [38,55,144,238,311,451,607] 4 16 true (FrontierCachedGrid.build 618 [16,12,3,238,0])=true := by
  decide +kernel

end Erdos41.GlobalAnchored11Certificate
#print axioms Erdos41.GlobalAnchored11Certificate.node_0_3_12_16
