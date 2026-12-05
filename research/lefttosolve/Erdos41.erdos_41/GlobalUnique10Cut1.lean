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

theorem off_0_1_4_13_32 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [32,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_33 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [33,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,4,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [13,4,1,0] [32,33,36,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4_13_32
  next => exact off_0_1_4_13_33
  next => exact off_0_1_4_13_36
  next => exact off_0_1_4_13_40
  next => exact off_0_1_4_13_41
  next => exact off_0_1_4_13_42
  next => exact off_0_1_4_13_43
  next => exact off_0_1_4_13_44
  next => exact off_0_1_4_13_45
  next => exact off_0_1_4_13_46
  next => exact off_0_1_4_13_47
  next => exact off_0_1_4_13_48
  next => exact off_0_1_4_13_49
  next => exact off_0_1_4_13_50
  next => exact off_0_1_4_13_51
  next => exact off_0_1_4_13_52

theorem off_0_1_4_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [24,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_35 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [35,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,4,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [15,4,1,0] [24,35,36,38,39,42,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4_15_24
  next => exact off_0_1_4_15_35
  next => exact off_0_1_4_15_36
  next => exact off_0_1_4_15_38
  next => exact off_0_1_4_15_39
  next => exact off_0_1_4_15_42
  next => exact off_0_1_4_15_46
  next => exact off_0_1_4_15_47
  next => exact off_0_1_4_15_48
  next => exact off_0_1_4_15_49
  next => exact off_0_1_4_15_50
  next => exact off_0_1_4_15_51
  next => exact off_0_1_4_15_52

theorem off_0_1_4_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4_13
  next => exact off_0_1_4_14
  next => exact off_0_1_4_15
  next => exact off_0_1_4_16
  next => exact off_0_1_4_17
  next => exact off_0_1_4_18
  next => exact off_0_1_4_19
  next => exact off_0_1_4_20
  next => exact off_0_1_4_21
  next => exact off_0_1_4_22
  next => exact off_0_1_4_23
  next => exact off_0_1_4_24
  next => exact off_0_1_4_25
  next => exact off_0_1_4_26

theorem off_0_1_5_12_32 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [32,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_33 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [33,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,5,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [12,5,1,0] [32,33,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_5_12_32
  next => exact off_0_1_5_12_33
  next => exact off_0_1_5_12_37
  next => exact off_0_1_5_12_38
  next => exact off_0_1_5_12_39
  next => exact off_0_1_5_12_40
  next => exact off_0_1_5_12_41
  next => exact off_0_1_5_12_42
  next => exact off_0_1_5_12_43
  next => exact off_0_1_5_12_44
  next => exact off_0_1_5_12_45
  next => exact off_0_1_5_12_46
  next => exact off_0_1_5_12_47
  next => exact off_0_1_5_12_48
  next => exact off_0_1_5_12_49
  next => exact off_0_1_5_12_50
  next => exact off_0_1_5_12_51
  next => exact off_0_1_5_12_52

theorem off_0_1_5_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [5,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [5,1,0] [12,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_5_12
  next => exact off_0_1_5_16
  next => exact off_0_1_5_17
  next => exact off_0_1_5_18
  next => exact off_0_1_5_19
  next => exact off_0_1_5_20
  next => exact off_0_1_5_21
  next => exact off_0_1_5_22
  next => exact off_0_1_5_23
  next => exact off_0_1_5_24
  next => exact off_0_1_5_25
  next => exact off_0_1_5_26

theorem off_0_1_6_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [6,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [6,1,0] [14,15,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_6_14
  next => exact off_0_1_6_15
  next => exact off_0_1_6_19
  next => exact off_0_1_6_20
  next => exact off_0_1_6_21
  next => exact off_0_1_6_22
  next => exact off_0_1_6_23
  next => exact off_0_1_6_24
  next => exact off_0_1_6_25
  next => exact off_0_1_6_26

theorem off_0_1_7_11_30 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [30,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_34 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [34,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_35 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [35,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [11,7,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [11,7,1,0] [30,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_7_11_30
  next => exact off_0_1_7_11_34
  next => exact off_0_1_7_11_35
  next => exact off_0_1_7_11_36
  next => exact off_0_1_7_11_37
  next => exact off_0_1_7_11_38
  next => exact off_0_1_7_11_39
  next => exact off_0_1_7_11_40
  next => exact off_0_1_7_11_41
  next => exact off_0_1_7_11_42
  next => exact off_0_1_7_11_43
  next => exact off_0_1_7_11_44
  next => exact off_0_1_7_11_45
  next => exact off_0_1_7_11_46
  next => exact off_0_1_7_11_47
  next => exact off_0_1_7_11_48
  next => exact off_0_1_7_11_49
  next => exact off_0_1_7_11_50
  next => exact off_0_1_7_11_51
  next => exact off_0_1_7_11_52

theorem off_0_1_7_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [7,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [7,1,0] [11,16,17,18,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_7_11
  next => exact off_0_1_7_16
  next => exact off_0_1_7_17
  next => exact off_0_1_7_18
  next => exact off_0_1_7_22
  next => exact off_0_1_7_23
  next => exact off_0_1_7_24
  next => exact off_0_1_7_25
  next => exact off_0_1_7_26

theorem off_0_1_8_11_34 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [34,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_35 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [35,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_37 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [37,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_38 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [38,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_40 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [40,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_42 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [42,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [11,8,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 5 4 [11,8,1,0] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_8_11_34
  next => exact off_0_1_8_11_35
  next => exact off_0_1_8_11_36
  next => exact off_0_1_8_11_37
  next => exact off_0_1_8_11_38
  next => exact off_0_1_8_11_39
  next => exact off_0_1_8_11_40
  next => exact off_0_1_8_11_41
  next => exact off_0_1_8_11_42
  next => exact off_0_1_8_11_43
  next => exact off_0_1_8_11_44
  next => exact off_0_1_8_11_45
  next => exact off_0_1_8_11_46
  next => exact off_0_1_8_11_47
  next => exact off_0_1_8_11_48
  next => exact off_0_1_8_11_49
  next => exact off_0_1_8_11_50
  next => exact off_0_1_8_11_51
  next => exact off_0_1_8_11_52

theorem off_0_1_8_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [8,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [8,1,0] [11,13,18,19,20,21,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_8_11
  next => exact off_0_1_8_13
  next => exact off_0_1_8_18
  next => exact off_0_1_8_19
  next => exact off_0_1_8_20
  next => exact off_0_1_8_21
  next => exact off_0_1_8_25
  next => exact off_0_1_8_26

theorem off_0_1_9_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [9,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [9,1,0] [12,14,15,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_9_12
  next => exact off_0_1_9_14
  next => exact off_0_1_9_15
  next => exact off_0_1_9_20
  next => exact off_0_1_9_21
  next => exact off_0_1_9_22
  next => exact off_0_1_9_23
  next => exact off_0_1_9_24

theorem off_0_1_10_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,10,1,0]=true := by
  decide +kernel

theorem off_0_1_10 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [10,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [10,1,0] [13,14,16,17,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_10_13
  next => exact off_0_1_10_14
  next => exact off_0_1_10_16
  next => exact off_0_1_10_17
  next => exact off_0_1_10_22
  next => exact off_0_1_10_23
  next => exact off_0_1_10_24
  next => exact off_0_1_10_25
  next => exact off_0_1_10_26

theorem off_0_1_11_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,11,1,0]=true := by
  decide +kernel

theorem off_0_1_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [11,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [11,1,0] [14,15,17,18,19,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_11_14
  next => exact off_0_1_11_15
  next => exact off_0_1_11_17
  next => exact off_0_1_11_18
  next => exact off_0_1_11_19
  next => exact off_0_1_11_24
  next => exact off_0_1_11_25
  next => exact off_0_1_11_26

theorem off_0_1 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 8 2 [1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 7 2 [1,0] [4,5,6,7,8,9,10,11] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4
  next => exact off_0_1_5
  next => exact off_0_1_6
  next => exact off_0_1_7
  next => exact off_0_1_8
  next => exact off_0_1_9
  next => exact off_0_1_10
  next => exact off_0_1_11

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.off_0_1
