module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part8

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_20_41_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,41,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_41 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [41,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [41,20,11,4,0] [76,79,84,88,90,95,96,97,100,104,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_41_76
  next => exact off_0_4_11_20_41_79
  next => exact off_0_4_11_20_41_84
  next => exact off_0_4_11_20_41_88
  next => exact off_0_4_11_20_41_90
  next => exact off_0_4_11_20_41_95
  next => exact off_0_4_11_20_41_96
  next => exact off_0_4_11_20_41_97
  next => exact off_0_4_11_20_41_100
  next => exact off_0_4_11_20_41_104
  next => exact off_0_4_11_20_41_105
  next => exact off_0_4_11_20_41_106
  next => exact off_0_4_11_20_41_107

theorem off_0_4_11_20_46_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,46,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,20,11,4,0] [80,87,89,91,93,94,100,102,105,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_46_80
  next => exact off_0_4_11_20_46_87
  next => exact off_0_4_11_20_46_89
  next => exact off_0_4_11_20_46_91
  next => exact off_0_4_11_20_46_93
  next => exact off_0_4_11_20_46_94
  next => exact off_0_4_11_20_46_100
  next => exact off_0_4_11_20_46_102
  next => exact off_0_4_11_20_46_105
  next => exact off_0_4_11_20_46_106

theorem off_0_4_11_20_48_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [54,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,48,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_48 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [48,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [48,20,11,4,0] [54,82,86,90,91,93,95,97,98,102,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_48_54
  next => exact off_0_4_11_20_48_82
  next => exact off_0_4_11_20_48_86
  next => exact off_0_4_11_20_48_90
  next => exact off_0_4_11_20_48_91
  next => exact off_0_4_11_20_48_93
  next => exact off_0_4_11_20_48_95
  next => exact off_0_4_11_20_48_97
  next => exact off_0_4_11_20_48_98
  next => exact off_0_4_11_20_48_102
  next => exact off_0_4_11_20_48_106

theorem off_0_4_11_20_50_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,50,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [50,20,11,4,0] [67,83,88,94,95,97,99,101,102,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_50_67
  next => exact off_0_4_11_20_50_83
  next => exact off_0_4_11_20_50_88
  next => exact off_0_4_11_20_50_94
  next => exact off_0_4_11_20_50_95
  next => exact off_0_4_11_20_50_97
  next => exact off_0_4_11_20_50_99
  next => exact off_0_4_11_20_50_101
  next => exact off_0_4_11_20_50_102
  next => exact off_0_4_11_20_50_106
  next => exact off_0_4_11_20_50_108

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_20_50
