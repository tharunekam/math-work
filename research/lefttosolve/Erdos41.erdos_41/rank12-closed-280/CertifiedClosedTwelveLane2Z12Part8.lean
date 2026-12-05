module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part7

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_19_58_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,58,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [58,19,12,2,0] [69,71,74,76,83,88,91,93,98,100,101,103,105,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_58_69
  next => exact off_0_2_12_19_58_71
  next => exact off_0_2_12_19_58_74
  next => exact off_0_2_12_19_58_76
  next => exact off_0_2_12_19_58_83
  next => exact off_0_2_12_19_58_88
  next => exact off_0_2_12_19_58_91
  next => exact off_0_2_12_19_58_93
  next => exact off_0_2_12_19_58_98
  next => exact off_0_2_12_19_58_100
  next => exact off_0_2_12_19_58_101
  next => exact off_0_2_12_19_58_103
  next => exact off_0_2_12_19_58_105
  next => exact off_0_2_12_19_58_108

theorem off_0_2_12_19_59_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,59,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [59,19,12,2,0] [70,72,75,77,84,91,98,100,102,103,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_59_70
  next => exact off_0_2_12_19_59_72
  next => exact off_0_2_12_19_59_75
  next => exact off_0_2_12_19_59_77
  next => exact off_0_2_12_19_59_84
  next => exact off_0_2_12_19_59_91
  next => exact off_0_2_12_19_59_98
  next => exact off_0_2_12_19_59_100
  next => exact off_0_2_12_19_59_102
  next => exact off_0_2_12_19_59_103
  next => exact off_0_2_12_19_59_105
  next => exact off_0_2_12_19_59_107

theorem off_0_2_12_19_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,19,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_19 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [19,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [19,12,2,0] [30,35,37,42,44,47,49,51,52,54,56,58,59,60,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_19_30
  next => exact off_0_2_12_19_35
  next => exact off_0_2_12_19_37
  next => exact off_0_2_12_19_42
  next => exact off_0_2_12_19_44
  next => exact off_0_2_12_19_47
  next => exact off_0_2_12_19_49
  next => exact off_0_2_12_19_51
  next => exact off_0_2_12_19_52
  next => exact off_0_2_12_19_54
  next => exact off_0_2_12_19_56
  next => exact off_0_2_12_19_58
  next => exact off_0_2_12_19_59
  next => exact off_0_2_12_19_60
  next => exact off_0_2_12_19_61
  next => exact off_0_2_12_19_62

theorem off_0_2_12_21_37_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,37,21,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_21_37_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,37,21,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_21_37_100
