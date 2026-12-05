module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part1

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_16_49_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [49,16,11,4,0] [62,74,79,84,85,88,95,96,97,100,104,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_49_62
  next => exact off_0_4_11_16_49_74
  next => exact off_0_4_11_16_49_79
  next => exact off_0_4_11_16_49_84
  next => exact off_0_4_11_16_49_85
  next => exact off_0_4_11_16_49_88
  next => exact off_0_4_11_16_49_95
  next => exact off_0_4_11_16_49_96
  next => exact off_0_4_11_16_49_97
  next => exact off_0_4_11_16_49_100
  next => exact off_0_4_11_16_49_104
  next => exact off_0_4_11_16_49_107
  next => exact off_0_4_11_16_49_108

theorem off_0_4_11_16_50_63 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [63,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,50,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [50,16,11,4,0] [63,76,81,83,86,87,90,97,98,99,102,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_50_63
  next => exact off_0_4_11_16_50_76
  next => exact off_0_4_11_16_50_81
  next => exact off_0_4_11_16_50_83
  next => exact off_0_4_11_16_50_86
  next => exact off_0_4_11_16_50_87
  next => exact off_0_4_11_16_50_90
  next => exact off_0_4_11_16_50_97
  next => exact off_0_4_11_16_50_98
  next => exact off_0_4_11_16_50_99
  next => exact off_0_4_11_16_50_102
  next => exact off_0_4_11_16_50_106

theorem off_0_4_11_16_51_64 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [64,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,51,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [51,16,11,4,0] [64,76,77,85,88,89,92,99,100,101,104,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_51_64
  next => exact off_0_4_11_16_51_76
  next => exact off_0_4_11_16_51_77
  next => exact off_0_4_11_16_51_85
  next => exact off_0_4_11_16_51_88
  next => exact off_0_4_11_16_51_89
  next => exact off_0_4_11_16_51_92
  next => exact off_0_4_11_16_51_99
  next => exact off_0_4_11_16_51_100
  next => exact off_0_4_11_16_51_101
  next => exact off_0_4_11_16_51_104
  next => exact off_0_4_11_16_51_108

theorem off_0_4_11_16_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_66 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [66,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,53,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,16,11,4,0] [66,82,87,89,92,93,96,103,104,105,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_53_66
  next => exact off_0_4_11_16_53_82
  next => exact off_0_4_11_16_53_87
  next => exact off_0_4_11_16_53_89
  next => exact off_0_4_11_16_53_92
  next => exact off_0_4_11_16_53_93
  next => exact off_0_4_11_16_53_96
  next => exact off_0_4_11_16_53_103
  next => exact off_0_4_11_16_53_104
  next => exact off_0_4_11_16_53_105
  next => exact off_0_4_11_16_53_108

theorem off_0_4_11_16_54_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,54,16,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_16_54_91
