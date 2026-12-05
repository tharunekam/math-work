module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part11

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_23_38_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,38,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_38 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [38,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [38,23,12,2,0] [77,81,83,92,93,94,96,98,101,103,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_38_77
  next => exact off_0_2_12_23_38_81
  next => exact off_0_2_12_23_38_83
  next => exact off_0_2_12_23_38_92
  next => exact off_0_2_12_23_38_93
  next => exact off_0_2_12_23_38_94
  next => exact off_0_2_12_23_38_96
  next => exact off_0_2_12_23_38_98
  next => exact off_0_2_12_23_38_101
  next => exact off_0_2_12_23_38_103
  next => exact off_0_2_12_23_38_104
  next => exact off_0_2_12_23_38_105
  next => exact off_0_2_12_23_38_106
  next => exact off_0_2_12_23_38_107
  next => exact off_0_2_12_23_38_108

theorem off_0_2_12_23_39_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,39,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_39 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [39,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [39,23,12,2,0] [75,79,84,91,95,96,98,100,102,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_39_75
  next => exact off_0_2_12_23_39_79
  next => exact off_0_2_12_23_39_84
  next => exact off_0_2_12_23_39_91
  next => exact off_0_2_12_23_39_95
  next => exact off_0_2_12_23_39_96
  next => exact off_0_2_12_23_39_98
  next => exact off_0_2_12_23_39_100
  next => exact off_0_2_12_23_39_102
  next => exact off_0_2_12_23_39_104
  next => exact off_0_2_12_23_39_106
  next => exact off_0_2_12_23_39_107
  next => exact off_0_2_12_23_39_108

theorem off_0_2_12_23_40_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,40,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_40 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [40,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [40,23,12,2,0] [77,81,83,87,93,94,98,100,102,104,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_40_77
  next => exact off_0_2_12_23_40_81
  next => exact off_0_2_12_23_40_83
  next => exact off_0_2_12_23_40_87
  next => exact off_0_2_12_23_40_93
  next => exact off_0_2_12_23_40_94
  next => exact off_0_2_12_23_40_98
  next => exact off_0_2_12_23_40_100
  next => exact off_0_2_12_23_40_102
  next => exact off_0_2_12_23_40_104
  next => exact off_0_2_12_23_40_105
  next => exact off_0_2_12_23_40_107

theorem off_0_2_12_23_41_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,41,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_41 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [41,23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [41,23,12,2,0] [79,86,89,95,96,97,102,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_41_79
  next => exact off_0_2_12_23_41_86
  next => exact off_0_2_12_23_41_89
  next => exact off_0_2_12_23_41_95
  next => exact off_0_2_12_23_41_96
  next => exact off_0_2_12_23_41_97
  next => exact off_0_2_12_23_41_102
  next => exact off_0_2_12_23_41_104
  next => exact off_0_2_12_23_41_106
  next => exact off_0_2_12_23_41_107
  next => exact off_0_2_12_23_41_108

theorem off_0_2_12_23_49_66 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [66,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,49,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_49_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,49,23,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_23_49_90
