module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import GlobalUnique10Cut1Chunk1

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.off_0_1_8_11_46
