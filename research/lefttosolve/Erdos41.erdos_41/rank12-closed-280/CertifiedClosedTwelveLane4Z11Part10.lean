module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part9

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_20_53_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [54,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [59,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,53,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,20,11,4,0] [54,59,72,81,83,87,92,94,96,100,101,103,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_53_54
  next => exact off_0_4_11_20_53_59
  next => exact off_0_4_11_20_53_72
  next => exact off_0_4_11_20_53_81
  next => exact off_0_4_11_20_53_83
  next => exact off_0_4_11_20_53_87
  next => exact off_0_4_11_20_53_92
  next => exact off_0_4_11_20_53_94
  next => exact off_0_4_11_20_53_96
  next => exact off_0_4_11_20_53_100
  next => exact off_0_4_11_20_53_101
  next => exact off_0_4_11_20_53_103
  next => exact off_0_4_11_20_53_105
  next => exact off_0_4_11_20_53_107
  next => exact off_0_4_11_20_53_108

theorem off_0_4_11_20_54_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [55,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,54,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [54,20,11,4,0] [55,73,75,80,82,87,89,91,96,98,102,103,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_54_55
  next => exact off_0_4_11_20_54_73
  next => exact off_0_4_11_20_54_75
  next => exact off_0_4_11_20_54_80
  next => exact off_0_4_11_20_54_82
  next => exact off_0_4_11_20_54_87
  next => exact off_0_4_11_20_54_89
  next => exact off_0_4_11_20_54_91
  next => exact off_0_4_11_20_54_96
  next => exact off_0_4_11_20_54_98
  next => exact off_0_4_11_20_54_102
  next => exact off_0_4_11_20_54_103
  next => exact off_0_4_11_20_54_105
  next => exact off_0_4_11_20_54_107

theorem off_0_4_11_20_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [59,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_64 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [64,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,58,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [58,20,11,4,0] [59,64,75,79,84,86,88,91,93,95,97,99,102,104,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_58_59
  next => exact off_0_4_11_20_58_64
  next => exact off_0_4_11_20_58_75
  next => exact off_0_4_11_20_58_79
  next => exact off_0_4_11_20_58_84
  next => exact off_0_4_11_20_58_86
  next => exact off_0_4_11_20_58_88
  next => exact off_0_4_11_20_58_91
  next => exact off_0_4_11_20_58_93
  next => exact off_0_4_11_20_58_95
  next => exact off_0_4_11_20_58_97
  next => exact off_0_4_11_20_58_99
  next => exact off_0_4_11_20_58_102
  next => exact off_0_4_11_20_58_104
  next => exact off_0_4_11_20_58_106

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_20_58
