module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part8

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_21_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,21,12,2,0] [73,80,85,89,92,94,96,98,100,101,102,103,104,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_37_73
  next => exact off_0_2_12_21_37_80
  next => exact off_0_2_12_21_37_85
  next => exact off_0_2_12_21_37_89
  next => exact off_0_2_12_21_37_92
  next => exact off_0_2_12_21_37_94
  next => exact off_0_2_12_21_37_96
  next => exact off_0_2_12_21_37_98
  next => exact off_0_2_12_21_37_100
  next => exact off_0_2_12_21_37_101
  next => exact off_0_2_12_21_37_102
  next => exact off_0_2_12_21_37_103
  next => exact off_0_2_12_21_37_104
  next => exact off_0_2_12_21_37_105
  next => exact off_0_2_12_21_37_106
  next => exact off_0_2_12_21_37_108

theorem off_0_2_12_21_46_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,46,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,21,12,2,0] [72,85,87,91,93,95,97,98,103,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_46_72
  next => exact off_0_2_12_21_46_85
  next => exact off_0_2_12_21_46_87
  next => exact off_0_2_12_21_46_91
  next => exact off_0_2_12_21_46_93
  next => exact off_0_2_12_21_46_95
  next => exact off_0_2_12_21_46_97
  next => exact off_0_2_12_21_46_98
  next => exact off_0_2_12_21_46_103
  next => exact off_0_2_12_21_46_106
  next => exact off_0_2_12_21_46_107
  next => exact off_0_2_12_21_46_108

theorem off_0_2_12_21_47_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,47,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,21,12,2,0] [62,74,79,81,86,88,93,95,97,98,100,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_47_62
  next => exact off_0_2_12_21_47_74
  next => exact off_0_2_12_21_47_79
  next => exact off_0_2_12_21_47_81
  next => exact off_0_2_12_21_47_86
  next => exact off_0_2_12_21_47_88
  next => exact off_0_2_12_21_47_93
  next => exact off_0_2_12_21_47_95
  next => exact off_0_2_12_21_47_97
  next => exact off_0_2_12_21_47_98
  next => exact off_0_2_12_21_47_100
  next => exact off_0_2_12_21_47_105
  next => exact off_0_2_12_21_47_107

theorem off_0_2_12_21_48_64 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [64,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,48,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_48 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [48,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [48,21,12,2,0] [64,80,83,89,91,95,97,99,100,101,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_48_64
  next => exact off_0_2_12_21_48_80
  next => exact off_0_2_12_21_48_83
  next => exact off_0_2_12_21_48_89
  next => exact off_0_2_12_21_48_91
  next => exact off_0_2_12_21_48_95
  next => exact off_0_2_12_21_48_97
  next => exact off_0_2_12_21_48_99
  next => exact off_0_2_12_21_48_100
  next => exact off_0_2_12_21_48_101
  next => exact off_0_2_12_21_48_107

theorem off_0_2_12_21_53_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,53,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,21,12,2,0] [68,78,79,80,88,89,90,98,99,100,101,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_53_68
  next => exact off_0_2_12_21_53_78
  next => exact off_0_2_12_21_53_79
  next => exact off_0_2_12_21_53_80
  next => exact off_0_2_12_21_53_88
  next => exact off_0_2_12_21_53_89
  next => exact off_0_2_12_21_53_90
  next => exact off_0_2_12_21_53_98
  next => exact off_0_2_12_21_53_99
  next => exact off_0_2_12_21_53_100
  next => exact off_0_2_12_21_53_101
  next => exact off_0_2_12_21_53_105
  next => exact off_0_2_12_21_53_107

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_21_53
