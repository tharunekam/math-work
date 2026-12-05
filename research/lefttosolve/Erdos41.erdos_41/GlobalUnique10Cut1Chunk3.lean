module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import GlobalUnique10Cut1Chunk2

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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
