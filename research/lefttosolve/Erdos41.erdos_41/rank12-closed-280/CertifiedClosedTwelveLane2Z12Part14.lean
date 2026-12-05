module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part13

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_23_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [23,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [23,12,2,0] [30,38,39,40,41,49,50,51,52,53,59,60,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_23_30
  next => exact off_0_2_12_23_38
  next => exact off_0_2_12_23_39
  next => exact off_0_2_12_23_40
  next => exact off_0_2_12_23_41
  next => exact off_0_2_12_23_49
  next => exact off_0_2_12_23_50
  next => exact off_0_2_12_23_51
  next => exact off_0_2_12_23_52
  next => exact off_0_2_12_23_53
  next => exact off_0_2_12_23_59
  next => exact off_0_2_12_23_60
  next => exact off_0_2_12_23_61
  next => exact off_0_2_12_23_62

theorem off_0_2_12_25_41_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,41,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_41 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [41,25,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [41,25,12,2,0] [81,85,88,97,100,101,102,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_25_41_81
  next => exact off_0_2_12_25_41_85
  next => exact off_0_2_12_25_41_88
  next => exact off_0_2_12_25_41_97
  next => exact off_0_2_12_25_41_100
  next => exact off_0_2_12_25_41_101
  next => exact off_0_2_12_25_41_102
  next => exact off_0_2_12_25_41_104
  next => exact off_0_2_12_25_41_106
  next => exact off_0_2_12_25_41_108

theorem off_0_2_12_25_42_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,42,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,25,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [42,25,12,2,0] [81,83,87,91,93,98,100,103,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_25_42_81
  next => exact off_0_2_12_25_42_83
  next => exact off_0_2_12_25_42_87
  next => exact off_0_2_12_25_42_91
  next => exact off_0_2_12_25_42_93
  next => exact off_0_2_12_25_42_98
  next => exact off_0_2_12_25_42_100
  next => exact off_0_2_12_25_42_103
  next => exact off_0_2_12_25_42_104
  next => exact off_0_2_12_25_42_106
  next => exact off_0_2_12_25_42_108

theorem off_0_2_12_25_43_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,43,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_43 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [43,25,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [43,25,12,2,0] [77,83,85,90,95,100,101,103,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_25_43_77
  next => exact off_0_2_12_25_43_83
  next => exact off_0_2_12_25_43_85
  next => exact off_0_2_12_25_43_90
  next => exact off_0_2_12_25_43_95
  next => exact off_0_2_12_25_43_100
  next => exact off_0_2_12_25_43_101
  next => exact off_0_2_12_25_43_103
  next => exact off_0_2_12_25_43_106
  next => exact off_0_2_12_25_43_108

theorem off_0_2_12_25_44_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,44,25,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_25_44_83
