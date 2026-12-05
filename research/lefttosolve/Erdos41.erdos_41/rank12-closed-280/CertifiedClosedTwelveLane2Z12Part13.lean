module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part12

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_23_49_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [49,23,12,2,0] [66,78,79,89,90,92,99,102,103,104,105] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_49_66
  next => exact off_0_2_12_23_49_78
  next => exact off_0_2_12_23_49_79
  next => exact off_0_2_12_23_49_89
  next => exact off_0_2_12_23_49_90
  next => exact off_0_2_12_23_49_92
  next => exact off_0_2_12_23_49_99
  next => exact off_0_2_12_23_49_102
  next => exact off_0_2_12_23_49_103
  next => exact off_0_2_12_23_49_104
  next => exact off_0_2_12_23_49_105

theorem off_0_2_12_23_50_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [53,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,50,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [50,23,12,2,0] [53,68,80,91,93,95,97,101,103,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_50_53
  next => exact off_0_2_12_23_50_68
  next => exact off_0_2_12_23_50_80
  next => exact off_0_2_12_23_50_91
  next => exact off_0_2_12_23_50_93
  next => exact off_0_2_12_23_50_95
  next => exact off_0_2_12_23_50_97
  next => exact off_0_2_12_23_50_101
  next => exact off_0_2_12_23_50_103
  next => exact off_0_2_12_23_50_105
  next => exact off_0_2_12_23_50_106
  next => exact off_0_2_12_23_50_107

theorem off_0_2_12_23_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [59,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,52,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [52,23,12,2,0] [59,68,88,89,95,97,99,101,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_52_59
  next => exact off_0_2_12_23_52_68
  next => exact off_0_2_12_23_52_88
  next => exact off_0_2_12_23_52_89
  next => exact off_0_2_12_23_52_95
  next => exact off_0_2_12_23_52_97
  next => exact off_0_2_12_23_52_99
  next => exact off_0_2_12_23_52_101
  next => exact off_0_2_12_23_52_105
  next => exact off_0_2_12_23_52_107
  next => exact off_0_2_12_23_52_108

theorem off_0_2_12_23_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_66 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [66,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,59,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [59,23,12,2,0] [62,66,75,76,86,87,88,89,98,99,100,102] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_59_62
  next => exact off_0_2_12_23_59_66
  next => exact off_0_2_12_23_59_75
  next => exact off_0_2_12_23_59_76
  next => exact off_0_2_12_23_59_86
  next => exact off_0_2_12_23_59_87
  next => exact off_0_2_12_23_59_88
  next => exact off_0_2_12_23_59_89
  next => exact off_0_2_12_23_59_98
  next => exact off_0_2_12_23_59_99
  next => exact off_0_2_12_23_59_100
  next => exact off_0_2_12_23_59_102

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_23_59
