module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part23

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_31_42_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,31,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [42,31,12,2,0] [67,68,76,77,78,87,88,97,98,99,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_31_42_67
  next => exact off_0_2_12_31_42_68
  next => exact off_0_2_12_31_42_76
  next => exact off_0_2_12_31_42_77
  next => exact off_0_2_12_31_42_78
  next => exact off_0_2_12_31_42_87
  next => exact off_0_2_12_31_42_88
  next => exact off_0_2_12_31_42_97
  next => exact off_0_2_12_31_42_98
  next => exact off_0_2_12_31_42_99
  next => exact off_0_2_12_31_42_105
  next => exact off_0_2_12_31_42_106
  next => exact off_0_2_12_31_42_107
  next => exact off_0_2_12_31_42_108

theorem off_0_2_12_31_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [57,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,46,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,31,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,31,12,2,0] [57,83,86,97,98,101,103] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_31_46_57
  next => exact off_0_2_12_31_46_83
  next => exact off_0_2_12_31_46_86
  next => exact off_0_2_12_31_46_97
  next => exact off_0_2_12_31_46_98
  next => exact off_0_2_12_31_46_101
  next => exact off_0_2_12_31_46_103

theorem off_0_2_12_31_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [31,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [31,12,2,0] [42,44,46,47,49,54,56,57,59,61] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_31_42
  next => exact off_0_2_12_31_44
  next => exact off_0_2_12_31_46
  next => exact off_0_2_12_31_47
  next => exact off_0_2_12_31_49
  next => exact off_0_2_12_31_54
  next => exact off_0_2_12_31_56
  next => exact off_0_2_12_31_57
  next => exact off_0_2_12_31_59
  next => exact off_0_2_12_31_61

theorem off_0_2_12 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 9 3 [12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 8 3 [12,2,0] [15,19,21,23,25,27,28,29,30,31] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15
  next => exact off_0_2_12_19
  next => exact off_0_2_12_21
  next => exact off_0_2_12_23
  next => exact off_0_2_12_25
  next => exact off_0_2_12_27
  next => exact off_0_2_12_28
  next => exact off_0_2_12_29
  next => exact off_0_2_12_30
  next => exact off_0_2_12_31

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12
