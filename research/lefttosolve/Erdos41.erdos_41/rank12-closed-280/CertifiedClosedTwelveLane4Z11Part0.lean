module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_16_41_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,41,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_41 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [41,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [41,16,11,4,0] [72,79,80,81,84,88,92,95,97,99,100,102,104,105,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_41_72
  next => exact off_0_4_11_16_41_79
  next => exact off_0_4_11_16_41_80
  next => exact off_0_4_11_16_41_81
  next => exact off_0_4_11_16_41_84
  next => exact off_0_4_11_16_41_88
  next => exact off_0_4_11_16_41_92
  next => exact off_0_4_11_16_41_95
  next => exact off_0_4_11_16_41_97
  next => exact off_0_4_11_16_41_99
  next => exact off_0_4_11_16_41_100
  next => exact off_0_4_11_16_41_102
  next => exact off_0_4_11_16_41_104
  next => exact off_0_4_11_16_41_105
  next => exact off_0_4_11_16_41_106

theorem off_0_4_11_16_42_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,42,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [42,16,11,4,0] [67,71,81,82,83,86,90,93,97,98,101,102,103,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_42_67
  next => exact off_0_4_11_16_42_71
  next => exact off_0_4_11_16_42_81
  next => exact off_0_4_11_16_42_82
  next => exact off_0_4_11_16_42_83
  next => exact off_0_4_11_16_42_86
  next => exact off_0_4_11_16_42_90
  next => exact off_0_4_11_16_42_93
  next => exact off_0_4_11_16_42_97
  next => exact off_0_4_11_16_42_98
  next => exact off_0_4_11_16_42_101
  next => exact off_0_4_11_16_42_102
  next => exact off_0_4_11_16_42_103
  next => exact off_0_4_11_16_42_105
  next => exact off_0_4_11_16_42_107
  next => exact off_0_4_11_16_42_108

theorem off_0_4_11_16_45_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,45,16,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_16_45_88
