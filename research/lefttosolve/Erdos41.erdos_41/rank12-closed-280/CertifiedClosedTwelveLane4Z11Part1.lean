module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part0

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_16_45_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,45,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_45 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [45,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [45,16,11,4,0] [71,76,80,87,88,89,92,96,99,100,104,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_45_71
  next => exact off_0_4_11_16_45_76
  next => exact off_0_4_11_16_45_80
  next => exact off_0_4_11_16_45_87
  next => exact off_0_4_11_16_45_88
  next => exact off_0_4_11_16_45_89
  next => exact off_0_4_11_16_45_92
  next => exact off_0_4_11_16_45_96
  next => exact off_0_4_11_16_45_99
  next => exact off_0_4_11_16_45_100
  next => exact off_0_4_11_16_45_104
  next => exact off_0_4_11_16_45_105
  next => exact off_0_4_11_16_45_107

theorem off_0_4_11_16_46_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [59,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,46,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,16,11,4,0] [59,75,79,82,89,90,91,94,98,101,102,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_46_59
  next => exact off_0_4_11_16_46_75
  next => exact off_0_4_11_16_46_79
  next => exact off_0_4_11_16_46_82
  next => exact off_0_4_11_16_46_89
  next => exact off_0_4_11_16_46_90
  next => exact off_0_4_11_16_46_91
  next => exact off_0_4_11_16_46_94
  next => exact off_0_4_11_16_46_98
  next => exact off_0_4_11_16_46_101
  next => exact off_0_4_11_16_46_102
  next => exact off_0_4_11_16_46_105
  next => exact off_0_4_11_16_46_107

theorem off_0_4_11_16_47_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [60,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,47,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,16,11,4,0] [60,77,80,81,84,91,92,93,96,100,103,104,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_47_60
  next => exact off_0_4_11_16_47_77
  next => exact off_0_4_11_16_47_80
  next => exact off_0_4_11_16_47_81
  next => exact off_0_4_11_16_47_84
  next => exact off_0_4_11_16_47_91
  next => exact off_0_4_11_16_47_92
  next => exact off_0_4_11_16_47_93
  next => exact off_0_4_11_16_47_96
  next => exact off_0_4_11_16_47_100
  next => exact off_0_4_11_16_47_103
  next => exact off_0_4_11_16_47_104
  next => exact off_0_4_11_16_47_107
  next => exact off_0_4_11_16_47_108

theorem off_0_4_11_16_49_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,49,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_49_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,49,16,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_16_49_96
