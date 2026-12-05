module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part3

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_16_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [59,16,11,4,0] [72,84,85,88,89,92,93,94,99,101,104,105,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_59_72
  next => exact off_0_4_11_16_59_84
  next => exact off_0_4_11_16_59_85
  next => exact off_0_4_11_16_59_88
  next => exact off_0_4_11_16_59_89
  next => exact off_0_4_11_16_59_92
  next => exact off_0_4_11_16_59_93
  next => exact off_0_4_11_16_59_94
  next => exact off_0_4_11_16_59_99
  next => exact off_0_4_11_16_59_101
  next => exact off_0_4_11_16_59_104
  next => exact off_0_4_11_16_59_105
  next => exact off_0_4_11_16_59_108

theorem off_0_4_11_16_60_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,60,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [60,16,11,4,0] [73,85,86,89,91,94,95,96,101,103,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_60_73
  next => exact off_0_4_11_16_60_85
  next => exact off_0_4_11_16_60_86
  next => exact off_0_4_11_16_60_89
  next => exact off_0_4_11_16_60_91
  next => exact off_0_4_11_16_60_94
  next => exact off_0_4_11_16_60_95
  next => exact off_0_4_11_16_60_96
  next => exact off_0_4_11_16_60_101
  next => exact off_0_4_11_16_60_103
  next => exact off_0_4_11_16_60_106
  next => exact off_0_4_11_16_60_107

theorem off_0_4_11_16_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [16,11,4,0] [41,42,45,46,47,49,50,51,52,53,54,55,56,57,58,59,60,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_41
  next => exact off_0_4_11_16_42
  next => exact off_0_4_11_16_45
  next => exact off_0_4_11_16_46
  next => exact off_0_4_11_16_47
  next => exact off_0_4_11_16_49
  next => exact off_0_4_11_16_50
  next => exact off_0_4_11_16_51
  next => exact off_0_4_11_16_52
  next => exact off_0_4_11_16_53
  next => exact off_0_4_11_16_54
  next => exact off_0_4_11_16_55
  next => exact off_0_4_11_16_56
  next => exact off_0_4_11_16_57
  next => exact off_0_4_11_16_58
  next => exact off_0_4_11_16_59
  next => exact off_0_4_11_16_60
  next => exact off_0_4_11_16_61
  next => exact off_0_4_11_16_62

theorem off_0_4_11_17_42_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [58,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,42,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [42,17,11,4,0] [58,75,81,82,83,85,89,94,96,99,100,102,103,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_42_58
  next => exact off_0_4_11_17_42_75
  next => exact off_0_4_11_17_42_81
  next => exact off_0_4_11_17_42_82
  next => exact off_0_4_11_17_42_83
  next => exact off_0_4_11_17_42_85
  next => exact off_0_4_11_17_42_89
  next => exact off_0_4_11_17_42_94
  next => exact off_0_4_11_17_42_96
  next => exact off_0_4_11_17_42_99
  next => exact off_0_4_11_17_42_100
  next => exact off_0_4_11_17_42_102
  next => exact off_0_4_11_17_42_103
  next => exact off_0_4_11_17_42_106
  next => exact off_0_4_11_17_42_107
  next => exact off_0_4_11_17_42_108

theorem off_0_4_11_17_44_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,44,17,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_17_44_69
