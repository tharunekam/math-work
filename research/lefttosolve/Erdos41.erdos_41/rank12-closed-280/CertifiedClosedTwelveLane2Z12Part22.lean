module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part21

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_29_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [29,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [29,12,2,0] [38,40,42,45,47,50,52,55,57,59,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_29_38
  next => exact off_0_2_12_29_40
  next => exact off_0_2_12_29_42
  next => exact off_0_2_12_29_45
  next => exact off_0_2_12_29_47
  next => exact off_0_2_12_29_50
  next => exact off_0_2_12_29_52
  next => exact off_0_2_12_29_55
  next => exact off_0_2_12_29_57
  next => exact off_0_2_12_29_59
  next => exact off_0_2_12_29_61
  next => exact off_0_2_12_29_62

theorem off_0_2_12_30_33_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,33,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_33 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [33,30,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [33,30,12,2,0] [77,80,83,98,100,101,102,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_30_33_77
  next => exact off_0_2_12_30_33_80
  next => exact off_0_2_12_30_33_83
  next => exact off_0_2_12_30_33_98
  next => exact off_0_2_12_30_33_100
  next => exact off_0_2_12_30_33_101
  next => exact off_0_2_12_30_33_102
  next => exact off_0_2_12_30_33_103
  next => exact off_0_2_12_30_33_104
  next => exact off_0_2_12_30_33_105
  next => exact off_0_2_12_30_33_106
  next => exact off_0_2_12_30_33_107
  next => exact off_0_2_12_30_33_108

theorem off_0_2_12_30_37_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,30,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,30,12,2,0] [71,89,91,94,96,98,101,103,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_30_37_71
  next => exact off_0_2_12_30_37_89
  next => exact off_0_2_12_30_37_91
  next => exact off_0_2_12_30_37_94
  next => exact off_0_2_12_30_37_96
  next => exact off_0_2_12_30_37_98
  next => exact off_0_2_12_30_37_101
  next => exact off_0_2_12_30_37_103
  next => exact off_0_2_12_30_37_105
  next => exact off_0_2_12_30_37_106
  next => exact off_0_2_12_30_37_108

theorem off_0_2_12_30_41_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,41,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_41 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [41,30,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [41,30,12,2,0] [74,75,85,95,96,102,103,104,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_30_41_74
  next => exact off_0_2_12_30_41_75
  next => exact off_0_2_12_30_41_85
  next => exact off_0_2_12_30_41_95
  next => exact off_0_2_12_30_41_96
  next => exact off_0_2_12_30_41_102
  next => exact off_0_2_12_30_41_103
  next => exact off_0_2_12_30_41_104
  next => exact off_0_2_12_30_41_105
  next => exact off_0_2_12_30_41_106
  next => exact off_0_2_12_30_41_107

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_30_41
