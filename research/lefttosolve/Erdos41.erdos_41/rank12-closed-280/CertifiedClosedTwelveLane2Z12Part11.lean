module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part10

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_23_30_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [30,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [30,23,12,2,0] [73,75,77,80,82,84,85,87,89,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_30_73
  next => exact off_0_2_12_23_30_75
  next => exact off_0_2_12_23_30_77
  next => exact off_0_2_12_23_30_80
  next => exact off_0_2_12_23_30_82
  next => exact off_0_2_12_23_30_84
  next => exact off_0_2_12_23_30_85
  next => exact off_0_2_12_23_30_87
  next => exact off_0_2_12_23_30_89
  next => exact off_0_2_12_23_30_91
  next => exact off_0_2_12_23_30_92
  next => exact off_0_2_12_23_30_93
  next => exact off_0_2_12_23_30_94
  next => exact off_0_2_12_23_30_95
  next => exact off_0_2_12_23_30_96
  next => exact off_0_2_12_23_30_97
  next => exact off_0_2_12_23_30_98
  next => exact off_0_2_12_23_30_99
  next => exact off_0_2_12_23_30_100
  next => exact off_0_2_12_23_30_101
  next => exact off_0_2_12_23_30_102
  next => exact off_0_2_12_23_30_103
  next => exact off_0_2_12_23_30_104
  next => exact off_0_2_12_23_30_105
  next => exact off_0_2_12_23_30_106
  next => exact off_0_2_12_23_30_107
  next => exact off_0_2_12_23_30_108

theorem off_0_2_12_23_38_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,38,23,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_23_38_104
