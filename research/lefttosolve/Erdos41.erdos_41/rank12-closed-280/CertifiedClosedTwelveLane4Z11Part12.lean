module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part11

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_21_30_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [30,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [30,21,11,4,0] [74,76,78,80,83,84,85,87,88,89,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_30_74
  next => exact off_0_4_11_21_30_76
  next => exact off_0_4_11_21_30_78
  next => exact off_0_4_11_21_30_80
  next => exact off_0_4_11_21_30_83
  next => exact off_0_4_11_21_30_84
  next => exact off_0_4_11_21_30_85
  next => exact off_0_4_11_21_30_87
  next => exact off_0_4_11_21_30_88
  next => exact off_0_4_11_21_30_89
  next => exact off_0_4_11_21_30_91
  next => exact off_0_4_11_21_30_92
  next => exact off_0_4_11_21_30_93
  next => exact off_0_4_11_21_30_94
  next => exact off_0_4_11_21_30_95
  next => exact off_0_4_11_21_30_96
  next => exact off_0_4_11_21_30_97
  next => exact off_0_4_11_21_30_98
  next => exact off_0_4_11_21_30_99
  next => exact off_0_4_11_21_30_100
  next => exact off_0_4_11_21_30_101
  next => exact off_0_4_11_21_30_102
  next => exact off_0_4_11_21_30_103
  next => exact off_0_4_11_21_30_104
  next => exact off_0_4_11_21_30_105
  next => exact off_0_4_11_21_30_106
  next => exact off_0_4_11_21_30_107
  next => exact off_0_4_11_21_30_108

theorem off_0_4_11_21_37_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,21,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_21_37_105
