module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part6

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_19_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,19,12,2,0] [60,79,86,88,91,93,95,97,98,100,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_47_60
  next => exact off_0_2_12_19_47_79
  next => exact off_0_2_12_19_47_86
  next => exact off_0_2_12_19_47_88
  next => exact off_0_2_12_19_47_91
  next => exact off_0_2_12_19_47_93
  next => exact off_0_2_12_19_47_95
  next => exact off_0_2_12_19_47_97
  next => exact off_0_2_12_19_47_98
  next => exact off_0_2_12_19_47_100
  next => exact off_0_2_12_19_47_105
  next => exact off_0_2_12_19_47_107
  next => exact off_0_2_12_19_47_108

theorem off_0_2_12_19_49_65 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [65,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,49,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [49,19,12,2,0] [65,82,90,92,95,97,99,101,102,104,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_49_65
  next => exact off_0_2_12_19_49_82
  next => exact off_0_2_12_19_49_90
  next => exact off_0_2_12_19_49_92
  next => exact off_0_2_12_19_49_95
  next => exact off_0_2_12_19_49_97
  next => exact off_0_2_12_19_49_99
  next => exact off_0_2_12_19_49_101
  next => exact off_0_2_12_19_49_102
  next => exact off_0_2_12_19_49_104
  next => exact off_0_2_12_19_49_107

theorem off_0_2_12_19_51_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,51,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [51,19,12,2,0] [62,69,74,79,84,86,91,94,96,99,101,103,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_51_62
  next => exact off_0_2_12_19_51_69
  next => exact off_0_2_12_19_51_74
  next => exact off_0_2_12_19_51_79
  next => exact off_0_2_12_19_51_84
  next => exact off_0_2_12_19_51_86
  next => exact off_0_2_12_19_51_91
  next => exact off_0_2_12_19_51_94
  next => exact off_0_2_12_19_51_96
  next => exact off_0_2_12_19_51_99
  next => exact off_0_2_12_19_51_101
  next => exact off_0_2_12_19_51_103
  next => exact off_0_2_12_19_51_105
  next => exact off_0_2_12_19_51_106
  next => exact off_0_2_12_19_51_108

theorem off_0_2_12_19_52_63 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [63,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_65 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [65,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,52,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [52,19,12,2,0] [63,65,70,84,89,91,93,96,98,101,103,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_52_63
  next => exact off_0_2_12_19_52_65
  next => exact off_0_2_12_19_52_70
  next => exact off_0_2_12_19_52_84
  next => exact off_0_2_12_19_52_89
  next => exact off_0_2_12_19_52_91
  next => exact off_0_2_12_19_52_93
  next => exact off_0_2_12_19_52_96
  next => exact off_0_2_12_19_52_98
  next => exact off_0_2_12_19_52_101
  next => exact off_0_2_12_19_52_103
  next => exact off_0_2_12_19_52_105
  next => exact off_0_2_12_19_52_107
  next => exact off_0_2_12_19_52_108

theorem off_0_2_12_19_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,19,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_19_56
