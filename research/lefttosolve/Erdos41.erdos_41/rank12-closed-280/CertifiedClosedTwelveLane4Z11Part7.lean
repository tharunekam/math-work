module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part6

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_17_56_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,56,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [56,17,11,4,0] [72,81,83,85,87,92,93,96,98,100,103] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_56_72
  next => exact off_0_4_11_17_56_81
  next => exact off_0_4_11_17_56_83
  next => exact off_0_4_11_17_56_85
  next => exact off_0_4_11_17_56_87
  next => exact off_0_4_11_17_56_92
  next => exact off_0_4_11_17_56_93
  next => exact off_0_4_11_17_56_96
  next => exact off_0_4_11_17_56_98
  next => exact off_0_4_11_17_56_100
  next => exact off_0_4_11_17_56_103

theorem off_0_4_11_17_57_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,57,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [57,17,11,4,0] [73,82,88,89,94,95,98,100,102,105] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_57_73
  next => exact off_0_4_11_17_57_82
  next => exact off_0_4_11_17_57_88
  next => exact off_0_4_11_17_57_89
  next => exact off_0_4_11_17_57_94
  next => exact off_0_4_11_17_57_95
  next => exact off_0_4_11_17_57_98
  next => exact off_0_4_11_17_57_100
  next => exact off_0_4_11_17_57_102
  next => exact off_0_4_11_17_57_105

theorem off_0_4_11_17_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,60,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [60,17,11,4,0] [76,85,87,89,91,93,95,100,101,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_60_76
  next => exact off_0_4_11_17_60_85
  next => exact off_0_4_11_17_60_87
  next => exact off_0_4_11_17_60_89
  next => exact off_0_4_11_17_60_91
  next => exact off_0_4_11_17_60_93
  next => exact off_0_4_11_17_60_95
  next => exact off_0_4_11_17_60_100
  next => exact off_0_4_11_17_60_101
  next => exact off_0_4_11_17_60_104
  next => exact off_0_4_11_17_60_106
  next => exact off_0_4_11_17_60_108

theorem off_0_4_11_17_61_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,61,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [61,17,11,4,0] [77,90,93,96,97,102,103,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_61_77
  next => exact off_0_4_11_17_61_90
  next => exact off_0_4_11_17_61_93
  next => exact off_0_4_11_17_61_96
  next => exact off_0_4_11_17_61_97
  next => exact off_0_4_11_17_61_102
  next => exact off_0_4_11_17_61_103
  next => exact off_0_4_11_17_61_106
  next => exact off_0_4_11_17_61_108

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_17_61
