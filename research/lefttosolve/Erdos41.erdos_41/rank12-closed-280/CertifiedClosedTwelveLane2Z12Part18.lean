module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part17

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_28_31_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [31,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [31,28,12,2,0] [77,92,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_31_77
  next => exact off_0_2_12_28_31_92
  next => exact off_0_2_12_28_31_94
  next => exact off_0_2_12_28_31_95
  next => exact off_0_2_12_28_31_96
  next => exact off_0_2_12_28_31_97
  next => exact off_0_2_12_28_31_98
  next => exact off_0_2_12_28_31_99
  next => exact off_0_2_12_28_31_100
  next => exact off_0_2_12_28_31_101
  next => exact off_0_2_12_28_31_102
  next => exact off_0_2_12_28_31_103
  next => exact off_0_2_12_28_31_104
  next => exact off_0_2_12_28_31_105
  next => exact off_0_2_12_28_31_106
  next => exact off_0_2_12_28_31_107
  next => exact off_0_2_12_28_31_108

theorem off_0_2_12_28_35_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,35,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_35 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [35,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [35,28,12,2,0] [62,69,76,83,85,88,90,92,95,97,99,100,102,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_35_62
  next => exact off_0_2_12_28_35_69
  next => exact off_0_2_12_28_35_76
  next => exact off_0_2_12_28_35_83
  next => exact off_0_2_12_28_35_85
  next => exact off_0_2_12_28_35_88
  next => exact off_0_2_12_28_35_90
  next => exact off_0_2_12_28_35_92
  next => exact off_0_2_12_28_35_95
  next => exact off_0_2_12_28_35_97
  next => exact off_0_2_12_28_35_99
  next => exact off_0_2_12_28_35_100
  next => exact off_0_2_12_28_35_102
  next => exact off_0_2_12_28_35_104
  next => exact off_0_2_12_28_35_106
  next => exact off_0_2_12_28_35_107
  next => exact off_0_2_12_28_35_108

theorem off_0_2_12_28_37_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,28,12,2,0] [85,92,94,95,96,101,103,104,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_37_85
  next => exact off_0_2_12_28_37_92
  next => exact off_0_2_12_28_37_94
  next => exact off_0_2_12_28_37_95
  next => exact off_0_2_12_28_37_96
  next => exact off_0_2_12_28_37_101
  next => exact off_0_2_12_28_37_103
  next => exact off_0_2_12_28_37_104
  next => exact off_0_2_12_28_37_105
  next => exact off_0_2_12_28_37_106
  next => exact off_0_2_12_28_37_108

theorem off_0_2_12_28_39_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,39,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_39_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,39,28,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_28_39_108
