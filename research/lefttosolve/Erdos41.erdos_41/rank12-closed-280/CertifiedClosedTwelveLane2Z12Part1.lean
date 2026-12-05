module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part0

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_15_48_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,48,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_48 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [48,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [48,15,12,2,0] [67,77,80,85,88,89,90,95,100,101,102,103,105] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_48_67
  next => exact off_0_2_12_15_48_77
  next => exact off_0_2_12_15_48_80
  next => exact off_0_2_12_15_48_85
  next => exact off_0_2_12_15_48_88
  next => exact off_0_2_12_15_48_89
  next => exact off_0_2_12_15_48_90
  next => exact off_0_2_12_15_48_95
  next => exact off_0_2_12_15_48_100
  next => exact off_0_2_12_15_48_101
  next => exact off_0_2_12_15_48_102
  next => exact off_0_2_12_15_48_103
  next => exact off_0_2_12_15_48_105

theorem off_0_2_12_15_49_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,49,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [49,15,12,2,0] [78,82,87,90,91,92,97,102,103,104,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_49_78
  next => exact off_0_2_12_15_49_82
  next => exact off_0_2_12_15_49_87
  next => exact off_0_2_12_15_49_90
  next => exact off_0_2_12_15_49_91
  next => exact off_0_2_12_15_49_92
  next => exact off_0_2_12_15_49_97
  next => exact off_0_2_12_15_49_102
  next => exact off_0_2_12_15_49_103
  next => exact off_0_2_12_15_49_104
  next => exact off_0_2_12_15_49_105
  next => exact off_0_2_12_15_49_107

theorem off_0_2_12_15_50_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,50,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [50,15,12,2,0] [71,79,81,84,89,92,93,94,99,104,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_50_71
  next => exact off_0_2_12_15_50_79
  next => exact off_0_2_12_15_50_81
  next => exact off_0_2_12_15_50_84
  next => exact off_0_2_12_15_50_89
  next => exact off_0_2_12_15_50_92
  next => exact off_0_2_12_15_50_93
  next => exact off_0_2_12_15_50_94
  next => exact off_0_2_12_15_50_99
  next => exact off_0_2_12_15_50_104
  next => exact off_0_2_12_15_50_105
  next => exact off_0_2_12_15_50_106
  next => exact off_0_2_12_15_50_107

theorem off_0_2_12_15_51_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,51,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [51,15,12,2,0] [70,82,83,86,91,94,95,96,101,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_51_70
  next => exact off_0_2_12_15_51_82
  next => exact off_0_2_12_15_51_83
  next => exact off_0_2_12_15_51_86
  next => exact off_0_2_12_15_51_91
  next => exact off_0_2_12_15_51_94
  next => exact off_0_2_12_15_51_95
  next => exact off_0_2_12_15_51_96
  next => exact off_0_2_12_15_51_101
  next => exact off_0_2_12_15_51_106
  next => exact off_0_2_12_15_51_107
  next => exact off_0_2_12_15_51_108

theorem off_0_2_12_15_52_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,52,15,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_15_52_71
