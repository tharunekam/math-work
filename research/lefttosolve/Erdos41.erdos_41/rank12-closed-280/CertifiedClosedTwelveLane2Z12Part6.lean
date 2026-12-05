module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part5

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_19_37_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,19,12,2,0] [77,78,83,85,88,94,95,96,98,100,101,102,103,104,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_37_77
  next => exact off_0_2_12_19_37_78
  next => exact off_0_2_12_19_37_83
  next => exact off_0_2_12_19_37_85
  next => exact off_0_2_12_19_37_88
  next => exact off_0_2_12_19_37_94
  next => exact off_0_2_12_19_37_95
  next => exact off_0_2_12_19_37_96
  next => exact off_0_2_12_19_37_98
  next => exact off_0_2_12_19_37_100
  next => exact off_0_2_12_19_37_101
  next => exact off_0_2_12_19_37_102
  next => exact off_0_2_12_19_37_103
  next => exact off_0_2_12_19_37_104
  next => exact off_0_2_12_19_37_105
  next => exact off_0_2_12_19_37_106
  next => exact off_0_2_12_19_37_108

theorem off_0_2_12_19_42_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,42,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [42,19,12,2,0] [81,83,85,87,90,93,97,98,100,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_42_81
  next => exact off_0_2_12_19_42_83
  next => exact off_0_2_12_19_42_85
  next => exact off_0_2_12_19_42_87
  next => exact off_0_2_12_19_42_90
  next => exact off_0_2_12_19_42_93
  next => exact off_0_2_12_19_42_97
  next => exact off_0_2_12_19_42_98
  next => exact off_0_2_12_19_42_100
  next => exact off_0_2_12_19_42_104
  next => exact off_0_2_12_19_42_106
  next => exact off_0_2_12_19_42_108

theorem off_0_2_12_19_44_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,44,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [44,19,12,2,0] [72,77,85,87,89,91,92,97,99,102,104,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_44_72
  next => exact off_0_2_12_19_44_77
  next => exact off_0_2_12_19_44_85
  next => exact off_0_2_12_19_44_87
  next => exact off_0_2_12_19_44_89
  next => exact off_0_2_12_19_44_91
  next => exact off_0_2_12_19_44_92
  next => exact off_0_2_12_19_44_97
  next => exact off_0_2_12_19_44_99
  next => exact off_0_2_12_19_44_102
  next => exact off_0_2_12_19_44_104
  next => exact off_0_2_12_19_44_106

theorem off_0_2_12_19_47_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [60,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,47,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_47_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,47,19,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_19_47_108
