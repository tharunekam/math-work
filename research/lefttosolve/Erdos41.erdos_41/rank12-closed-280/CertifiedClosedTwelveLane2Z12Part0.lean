module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_15_44_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,44,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [44,15,12,2,0] [77,80,81,82,87,92,93,94,95,97,104,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_44_77
  next => exact off_0_2_12_15_44_80
  next => exact off_0_2_12_15_44_81
  next => exact off_0_2_12_15_44_82
  next => exact off_0_2_12_15_44_87
  next => exact off_0_2_12_15_44_92
  next => exact off_0_2_12_15_44_93
  next => exact off_0_2_12_15_44_94
  next => exact off_0_2_12_15_44_95
  next => exact off_0_2_12_15_44_97
  next => exact off_0_2_12_15_44_104
  next => exact off_0_2_12_15_44_106
  next => exact off_0_2_12_15_44_107

theorem off_0_2_12_15_46_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,46,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,15,12,2,0] [81,84,85,86,91,96,97,98,99,101,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_46_81
  next => exact off_0_2_12_15_46_84
  next => exact off_0_2_12_15_46_85
  next => exact off_0_2_12_15_46_86
  next => exact off_0_2_12_15_46_91
  next => exact off_0_2_12_15_46_96
  next => exact off_0_2_12_15_46_97
  next => exact off_0_2_12_15_46_98
  next => exact off_0_2_12_15_46_99
  next => exact off_0_2_12_15_46_101
  next => exact off_0_2_12_15_46_106

theorem off_0_2_12_15_47_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,47,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,15,12,2,0] [68,78,83,86,87,88,93,98,99,100,101,103,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_47_68
  next => exact off_0_2_12_15_47_78
  next => exact off_0_2_12_15_47_83
  next => exact off_0_2_12_15_47_86
  next => exact off_0_2_12_15_47_87
  next => exact off_0_2_12_15_47_88
  next => exact off_0_2_12_15_47_93
  next => exact off_0_2_12_15_47_98
  next => exact off_0_2_12_15_47_99
  next => exact off_0_2_12_15_47_100
  next => exact off_0_2_12_15_47_101
  next => exact off_0_2_12_15_47_103
  next => exact off_0_2_12_15_47_108

theorem off_0_2_12_15_48_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,48,15,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_15_48_77
