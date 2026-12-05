module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part4

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_17_44_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,44,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [44,17,11,4,0] [69,76,79,85,86,87,89,93,96,100,102,103,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_44_69
  next => exact off_0_4_11_17_44_76
  next => exact off_0_4_11_17_44_79
  next => exact off_0_4_11_17_44_85
  next => exact off_0_4_11_17_44_86
  next => exact off_0_4_11_17_44_87
  next => exact off_0_4_11_17_44_89
  next => exact off_0_4_11_17_44_93
  next => exact off_0_4_11_17_44_96
  next => exact off_0_4_11_17_44_100
  next => exact off_0_4_11_17_44_102
  next => exact off_0_4_11_17_44_103
  next => exact off_0_4_11_17_44_106
  next => exact off_0_4_11_17_44_107
  next => exact off_0_4_11_17_44_108

theorem off_0_4_11_17_46_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,46,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,17,11,4,0] [73,78,83,89,90,91,93,97,100,102,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_46_73
  next => exact off_0_4_11_17_46_78
  next => exact off_0_4_11_17_46_83
  next => exact off_0_4_11_17_46_89
  next => exact off_0_4_11_17_46_90
  next => exact off_0_4_11_17_46_91
  next => exact off_0_4_11_17_46_93
  next => exact off_0_4_11_17_46_97
  next => exact off_0_4_11_17_46_100
  next => exact off_0_4_11_17_46_102
  next => exact off_0_4_11_17_46_106
  next => exact off_0_4_11_17_46_107
  next => exact off_0_4_11_17_46_108

theorem off_0_4_11_17_48_64 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [64,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,48,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_48 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [48,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [48,17,11,4,0] [64,77,80,84,87,93,94,95,97,101,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_48_64
  next => exact off_0_4_11_17_48_77
  next => exact off_0_4_11_17_48_80
  next => exact off_0_4_11_17_48_84
  next => exact off_0_4_11_17_48_87
  next => exact off_0_4_11_17_48_93
  next => exact off_0_4_11_17_48_94
  next => exact off_0_4_11_17_48_95
  next => exact off_0_4_11_17_48_97
  next => exact off_0_4_11_17_48_101
  next => exact off_0_4_11_17_48_104
  next => exact off_0_4_11_17_48_106
  next => exact off_0_4_11_17_48_108

theorem off_0_4_11_17_49_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,49,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_49_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,49,17,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_17_49_103
