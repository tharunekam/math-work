module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part5

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_17_49_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [49,17,11,4,0] [78,82,84,86,89,95,96,97,99,103,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_49_78
  next => exact off_0_4_11_17_49_82
  next => exact off_0_4_11_17_49_84
  next => exact off_0_4_11_17_49_86
  next => exact off_0_4_11_17_49_89
  next => exact off_0_4_11_17_49_95
  next => exact off_0_4_11_17_49_96
  next => exact off_0_4_11_17_49_97
  next => exact off_0_4_11_17_49_99
  next => exact off_0_4_11_17_49_103
  next => exact off_0_4_11_17_49_106
  next => exact off_0_4_11_17_49_108

theorem off_0_4_11_17_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,52,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [52,17,11,4,0] [68,77,79,84,85,88,90,92,95,101,102,103,105] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_52_68
  next => exact off_0_4_11_17_52_77
  next => exact off_0_4_11_17_52_79
  next => exact off_0_4_11_17_52_84
  next => exact off_0_4_11_17_52_85
  next => exact off_0_4_11_17_52_88
  next => exact off_0_4_11_17_52_90
  next => exact off_0_4_11_17_52_92
  next => exact off_0_4_11_17_52_95
  next => exact off_0_4_11_17_52_101
  next => exact off_0_4_11_17_52_102
  next => exact off_0_4_11_17_52_103
  next => exact off_0_4_11_17_52_105

theorem off_0_4_11_17_53_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,53,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,17,11,4,0] [69,80,86,90,92,94,97,103,104,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_53_69
  next => exact off_0_4_11_17_53_80
  next => exact off_0_4_11_17_53_86
  next => exact off_0_4_11_17_53_90
  next => exact off_0_4_11_17_53_92
  next => exact off_0_4_11_17_53_94
  next => exact off_0_4_11_17_53_97
  next => exact off_0_4_11_17_53_103
  next => exact off_0_4_11_17_53_104
  next => exact off_0_4_11_17_53_105
  next => exact off_0_4_11_17_53_107

theorem off_0_4_11_17_54_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,54,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [54,17,11,4,0] [70,83,89,92,94,96,99,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_54_70
  next => exact off_0_4_11_17_54_83
  next => exact off_0_4_11_17_54_89
  next => exact off_0_4_11_17_54_92
  next => exact off_0_4_11_17_54_94
  next => exact off_0_4_11_17_54_96
  next => exact off_0_4_11_17_54_99
  next => exact off_0_4_11_17_54_105
  next => exact off_0_4_11_17_54_106
  next => exact off_0_4_11_17_54_107

theorem off_0_4_11_17_55_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,55,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [55,17,11,4,0] [71,84,90,91,94,96,98,101,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_55_71
  next => exact off_0_4_11_17_55_84
  next => exact off_0_4_11_17_55_90
  next => exact off_0_4_11_17_55_91
  next => exact off_0_4_11_17_55_94
  next => exact off_0_4_11_17_55_96
  next => exact off_0_4_11_17_55_98
  next => exact off_0_4_11_17_55_101
  next => exact off_0_4_11_17_55_107
  next => exact off_0_4_11_17_55_108

theorem off_0_4_11_17_56_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,56,17,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_17_56_72
