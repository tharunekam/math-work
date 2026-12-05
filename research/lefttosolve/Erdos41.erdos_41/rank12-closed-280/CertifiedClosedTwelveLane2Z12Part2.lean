module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part1

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_15_52_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,52,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [52,15,12,2,0] [71,73,81,83,84,85,88,93,96,97,98,103,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_52_71
  next => exact off_0_2_12_15_52_73
  next => exact off_0_2_12_15_52_81
  next => exact off_0_2_12_15_52_83
  next => exact off_0_2_12_15_52_84
  next => exact off_0_2_12_15_52_85
  next => exact off_0_2_12_15_52_88
  next => exact off_0_2_12_15_52_93
  next => exact off_0_2_12_15_52_96
  next => exact off_0_2_12_15_52_97
  next => exact off_0_2_12_15_52_98
  next => exact off_0_2_12_15_52_103
  next => exact off_0_2_12_15_52_108

theorem off_0_2_12_15_53_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,53,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,15,12,2,0] [74,85,86,87,90,95,98,99,100,105] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_53_74
  next => exact off_0_2_12_15_53_85
  next => exact off_0_2_12_15_53_86
  next => exact off_0_2_12_15_53_87
  next => exact off_0_2_12_15_53_90
  next => exact off_0_2_12_15_53_95
  next => exact off_0_2_12_15_53_98
  next => exact off_0_2_12_15_53_99
  next => exact off_0_2_12_15_53_100
  next => exact off_0_2_12_15_53_105

theorem off_0_2_12_15_54_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,54,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [54,15,12,2,0] [73,85,87,88,89,92,97,100,101,102,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_54_73
  next => exact off_0_2_12_15_54_85
  next => exact off_0_2_12_15_54_87
  next => exact off_0_2_12_15_54_88
  next => exact off_0_2_12_15_54_89
  next => exact off_0_2_12_15_54_92
  next => exact off_0_2_12_15_54_97
  next => exact off_0_2_12_15_54_100
  next => exact off_0_2_12_15_54_101
  next => exact off_0_2_12_15_54_102
  next => exact off_0_2_12_15_54_107

theorem off_0_2_12_15_55_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,55,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,15,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [55,15,12,2,0] [74,76,84,87,89,90,91,94,99,102,103,104] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_15_55_74
  next => exact off_0_2_12_15_55_76
  next => exact off_0_2_12_15_55_84
  next => exact off_0_2_12_15_55_87
  next => exact off_0_2_12_15_55_89
  next => exact off_0_2_12_15_55_90
  next => exact off_0_2_12_15_55_91
  next => exact off_0_2_12_15_55_94
  next => exact off_0_2_12_15_55_99
  next => exact off_0_2_12_15_55_102
  next => exact off_0_2_12_15_55_103
  next => exact off_0_2_12_15_55_104

theorem off_0_2_12_15_56_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,56,15,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_15_56_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,56,15,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_15_56_106
