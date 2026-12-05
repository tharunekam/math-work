module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_3_4_13_28 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [28,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_34 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [34,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,4,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [13,4,3,0] [28,34,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4_13_28
  next => exact off_0_3_4_13_34
  next => exact off_0_3_4_13_37
  next => exact off_0_3_4_13_38
  next => exact off_0_3_4_13_40
  next => exact off_0_3_4_13_41
  next => exact off_0_3_4_13_42
  next => exact off_0_3_4_13_43
  next => exact off_0_3_4_13_44
  next => exact off_0_3_4_13_45
  next => exact off_0_3_4_13_46
  next => exact off_0_3_4_13_47
  next => exact off_0_3_4_13_48
  next => exact off_0_3_4_13_49
  next => exact off_0_3_4_13_50
  next => exact off_0_3_4_13_51
  next => exact off_0_3_4_13_52

theorem off_0_3_4_14_30 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [30,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_33 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [33,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,4,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [14,4,3,0] [30,33,37,40,41,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4_14_30
  next => exact off_0_3_4_14_33
  next => exact off_0_3_4_14_37
  next => exact off_0_3_4_14_40
  next => exact off_0_3_4_14_41
  next => exact off_0_3_4_14_43
  next => exact off_0_3_4_14_44
  next => exact off_0_3_4_14_45
  next => exact off_0_3_4_14_46
  next => exact off_0_3_4_14_47
  next => exact off_0_3_4_14_48
  next => exact off_0_3_4_14_49
  next => exact off_0_3_4_14_50
  next => exact off_0_3_4_14_51
  next => exact off_0_3_4_14_52

theorem off_0_3_4_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [4,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [4,3,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4_13
  next => exact off_0_3_4_14
  next => exact off_0_3_4_15
  next => exact off_0_3_4_16
  next => exact off_0_3_4_17
  next => exact off_0_3_4_18
  next => exact off_0_3_4_19
  next => exact off_0_3_4_20
  next => exact off_0_3_4_21
  next => exact off_0_3_4_22
  next => exact off_0_3_4_23
  next => exact off_0_3_4_24
  next => exact off_0_3_4_25
  next => exact off_0_3_4_26

theorem off_0_3_5_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [5,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [5,3,0] [14,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_5_14
  next => exact off_0_3_5_16
  next => exact off_0_3_5_17
  next => exact off_0_3_5_18
  next => exact off_0_3_5_19
  next => exact off_0_3_5_20
  next => exact off_0_3_5_21
  next => exact off_0_3_5_22
  next => exact off_0_3_5_23
  next => exact off_0_3_5_24
  next => exact off_0_3_5_25
  next => exact off_0_3_5_26

theorem off_0_3_7_12_32 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [32,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_34 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [34,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_35 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [35,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,7,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [12,7,3,0] [32,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_7_12_32
  next => exact off_0_3_7_12_34
  next => exact off_0_3_7_12_35
  next => exact off_0_3_7_12_37
  next => exact off_0_3_7_12_38
  next => exact off_0_3_7_12_39
  next => exact off_0_3_7_12_40
  next => exact off_0_3_7_12_41
  next => exact off_0_3_7_12_42
  next => exact off_0_3_7_12_43
  next => exact off_0_3_7_12_44
  next => exact off_0_3_7_12_45
  next => exact off_0_3_7_12_46
  next => exact off_0_3_7_12_47
  next => exact off_0_3_7_12_48
  next => exact off_0_3_7_12_49
  next => exact off_0_3_7_12_50
  next => exact off_0_3_7_12_51
  next => exact off_0_3_7_12_52

theorem off_0_3_7_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [7,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [7,3,0] [12,16,19,20,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_7_12
  next => exact off_0_3_7_16
  next => exact off_0_3_7_19
  next => exact off_0_3_7_20
  next => exact off_0_3_7_22
  next => exact off_0_3_7_23
  next => exact off_0_3_7_24
  next => exact off_0_3_7_25
  next => exact off_0_3_7_26

theorem off_0_3_8_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,8,3,0]=true := by
  decide +kernel

theorem off_0_3_8 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [8,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [8,3,0] [15,17,20,22,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_8_15
  next => exact off_0_3_8_17
  next => exact off_0_3_8_20
  next => exact off_0_3_8_22
  next => exact off_0_3_8_23
  next => exact off_0_3_8_25
  next => exact off_0_3_8_26

theorem off_0_3_10_11_34 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [34,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_35 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [35,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,11,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [11,10,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [11,10,3,0] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_10_11_34
  next => exact off_0_3_10_11_35
  next => exact off_0_3_10_11_36
  next => exact off_0_3_10_11_37
  next => exact off_0_3_10_11_38
  next => exact off_0_3_10_11_39
  next => exact off_0_3_10_11_40
  next => exact off_0_3_10_11_41
  next => exact off_0_3_10_11_42
  next => exact off_0_3_10_11_43
  next => exact off_0_3_10_11_44
  next => exact off_0_3_10_11_45
  next => exact off_0_3_10_11_46
  next => exact off_0_3_10_11_47
  next => exact off_0_3_10_11_48
  next => exact off_0_3_10_11_49
  next => exact off_0_3_10_11_50
  next => exact off_0_3_10_11_51
  next => exact off_0_3_10_11_52

theorem off_0_3_10_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,10,3,0]=true := by
  decide +kernel

theorem off_0_3_10 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [10,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [10,3,0] [11,12,18,19,21,22,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_10_11
  next => exact off_0_3_10_12
  next => exact off_0_3_10_18
  next => exact off_0_3_10_19
  next => exact off_0_3_10_21
  next => exact off_0_3_10_22
  next => exact off_0_3_10_25
  next => exact off_0_3_10_26

theorem off_0_3_11_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,11,3,0]=true := by
  decide +kernel

theorem off_0_3_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [11,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [11,3,0] [12,13,18,20,21,23,24,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_11_12
  next => exact off_0_3_11_13
  next => exact off_0_3_11_18
  next => exact off_0_3_11_20
  next => exact off_0_3_11_21
  next => exact off_0_3_11_23
  next => exact off_0_3_11_24
  next => exact off_0_3_11_26

theorem off_0_3 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 8 2 [3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 7 2 [3,0] [4,5,7,8,10,11] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4
  next => exact off_0_3_5
  next => exact off_0_3_7
  next => exact off_0_3_8
  next => exact off_0_3_10
  next => exact off_0_3_11

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.off_0_3
