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

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.off_0_1_4_26
