module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part2

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_15_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [56,15,12,2,0] [75,77,89,91,92,93,96,101,104,105,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_56_75
  next => exact off_0_2_12_15_56_77
  next => exact off_0_2_12_15_56_89
  next => exact off_0_2_12_15_56_91
  next => exact off_0_2_12_15_56_92
  next => exact off_0_2_12_15_56_93
  next => exact off_0_2_12_15_56_96
  next => exact off_0_2_12_15_56_101
  next => exact off_0_2_12_15_56_104
  next => exact off_0_2_12_15_56_105
  next => exact off_0_2_12_15_56_106

theorem off_0_2_12_15_57_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,57,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [57,15,12,2,0] [76,88,91,93,94,95,98,103,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_57_76
  next => exact off_0_2_12_15_57_88
  next => exact off_0_2_12_15_57_91
  next => exact off_0_2_12_15_57_93
  next => exact off_0_2_12_15_57_94
  next => exact off_0_2_12_15_57_95
  next => exact off_0_2_12_15_57_98
  next => exact off_0_2_12_15_57_103
  next => exact off_0_2_12_15_57_106
  next => exact off_0_2_12_15_57_107
  next => exact off_0_2_12_15_57_108

theorem off_0_2_12_15_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,61,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [61,15,12,2,0] [80,82,90,93,96,99,101,102,103,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_61_80
  next => exact off_0_2_12_15_61_82
  next => exact off_0_2_12_15_61_90
  next => exact off_0_2_12_15_61_93
  next => exact off_0_2_12_15_61_96
  next => exact off_0_2_12_15_61_99
  next => exact off_0_2_12_15_61_101
  next => exact off_0_2_12_15_61_102
  next => exact off_0_2_12_15_61_103
  next => exact off_0_2_12_15_61_106

theorem off_0_2_12_15_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [15,12,2,0] [44,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_44
  next => exact off_0_2_12_15_46
  next => exact off_0_2_12_15_47
  next => exact off_0_2_12_15_48
  next => exact off_0_2_12_15_49
  next => exact off_0_2_12_15_50
  next => exact off_0_2_12_15_51
  next => exact off_0_2_12_15_52
  next => exact off_0_2_12_15_53
  next => exact off_0_2_12_15_54
  next => exact off_0_2_12_15_55
  next => exact off_0_2_12_15_56
  next => exact off_0_2_12_15_57
  next => exact off_0_2_12_15_58
  next => exact off_0_2_12_15_59
  next => exact off_0_2_12_15_60
  next => exact off_0_2_12_15_61
  next => exact off_0_2_12_15_62

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_15
