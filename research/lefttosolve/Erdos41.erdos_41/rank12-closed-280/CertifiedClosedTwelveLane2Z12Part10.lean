module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part9

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_21_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,57,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [57,21,12,2,0] [70,73,82,89,94,96,98,101,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_57_70
  next => exact off_0_2_12_21_57_73
  next => exact off_0_2_12_21_57_82
  next => exact off_0_2_12_21_57_89
  next => exact off_0_2_12_21_57_94
  next => exact off_0_2_12_21_57_96
  next => exact off_0_2_12_21_57_98
  next => exact off_0_2_12_21_57_101
  next => exact off_0_2_12_21_57_106
  next => exact off_0_2_12_21_57_107
  next => exact off_0_2_12_21_57_108

theorem off_0_2_12_21_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,60,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [60,21,12,2,0] [73,75,76,85,86,92,94,95,103,104,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_60_73
  next => exact off_0_2_12_21_60_75
  next => exact off_0_2_12_21_60_76
  next => exact off_0_2_12_21_60_85
  next => exact off_0_2_12_21_60_86
  next => exact off_0_2_12_21_60_92
  next => exact off_0_2_12_21_60_94
  next => exact off_0_2_12_21_60_95
  next => exact off_0_2_12_21_60_103
  next => exact off_0_2_12_21_60_104
  next => exact off_0_2_12_21_60_105
  next => exact off_0_2_12_21_60_107

theorem off_0_2_12_21_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [21,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [21,12,2,0] [37,46,47,48,53,55,56,57,58,60,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_21_37
  next => exact off_0_2_12_21_46
  next => exact off_0_2_12_21_47
  next => exact off_0_2_12_21_48
  next => exact off_0_2_12_21_53
  next => exact off_0_2_12_21_55
  next => exact off_0_2_12_21_56
  next => exact off_0_2_12_21_57
  next => exact off_0_2_12_21_58
  next => exact off_0_2_12_21_60
  next => exact off_0_2_12_21_62

theorem off_0_2_12_23_30_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,30,23,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_23_30_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,30,23,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_23_30_77
