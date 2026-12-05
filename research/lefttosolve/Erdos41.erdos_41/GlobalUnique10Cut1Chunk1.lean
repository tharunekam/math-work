module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import GlobalUnique10Cut1Chunk0

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.off_0_1_6
