module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part4

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_19_30_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,30,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_30 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [30,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [30,19,12,2,0] [63,73,74,80,81,82,83,84,85,87,89,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_30_63
  next => exact off_0_2_12_19_30_73
  next => exact off_0_2_12_19_30_74
  next => exact off_0_2_12_19_30_80
  next => exact off_0_2_12_19_30_81
  next => exact off_0_2_12_19_30_82
  next => exact off_0_2_12_19_30_83
  next => exact off_0_2_12_19_30_84
  next => exact off_0_2_12_19_30_85
  next => exact off_0_2_12_19_30_87
  next => exact off_0_2_12_19_30_89
  next => exact off_0_2_12_19_30_91
  next => exact off_0_2_12_19_30_92
  next => exact off_0_2_12_19_30_93
  next => exact off_0_2_12_19_30_94
  next => exact off_0_2_12_19_30_95
  next => exact off_0_2_12_19_30_96
  next => exact off_0_2_12_19_30_97
  next => exact off_0_2_12_19_30_98
  next => exact off_0_2_12_19_30_99
  next => exact off_0_2_12_19_30_100
  next => exact off_0_2_12_19_30_101
  next => exact off_0_2_12_19_30_102
  next => exact off_0_2_12_19_30_103
  next => exact off_0_2_12_19_30_104
  next => exact off_0_2_12_19_30_105
  next => exact off_0_2_12_19_30_106
  next => exact off_0_2_12_19_30_107
  next => exact off_0_2_12_19_30_108

theorem off_0_2_12_19_35_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,35,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_35 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [35,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [35,19,12,2,0] [76,79,83,88,90,92,94,95,96,97,98,99,100,102,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_35_76
  next => exact off_0_2_12_19_35_79
  next => exact off_0_2_12_19_35_83
  next => exact off_0_2_12_19_35_88
  next => exact off_0_2_12_19_35_90
  next => exact off_0_2_12_19_35_92
  next => exact off_0_2_12_19_35_94
  next => exact off_0_2_12_19_35_95
  next => exact off_0_2_12_19_35_96
  next => exact off_0_2_12_19_35_97
  next => exact off_0_2_12_19_35_98
  next => exact off_0_2_12_19_35_99
  next => exact off_0_2_12_19_35_100
  next => exact off_0_2_12_19_35_102
  next => exact off_0_2_12_19_35_104
  next => exact off_0_2_12_19_35_106
  next => exact off_0_2_12_19_35_107
  next => exact off_0_2_12_19_35_108

theorem off_0_2_12_19_37_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,37,19,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_19_37_96
