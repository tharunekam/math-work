module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part19

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_28_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [28,12,2,0] [31,35,37,39,43,45,47,49,51,53,55,57,59,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_31
  next => exact off_0_2_12_28_35
  next => exact off_0_2_12_28_37
  next => exact off_0_2_12_28_39
  next => exact off_0_2_12_28_43
  next => exact off_0_2_12_28_45
  next => exact off_0_2_12_28_47
  next => exact off_0_2_12_28_49
  next => exact off_0_2_12_28_51
  next => exact off_0_2_12_28_53
  next => exact off_0_2_12_28_55
  next => exact off_0_2_12_28_57
  next => exact off_0_2_12_28_59
  next => exact off_0_2_12_28_61
  next => exact off_0_2_12_28_62

theorem off_0_2_12_29_38_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [61,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,38,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_38 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [38,29,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [38,29,12,2,0] [61,71,80,89,95,97,98,99,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_29_38_61
  next => exact off_0_2_12_29_38_71
  next => exact off_0_2_12_29_38_80
  next => exact off_0_2_12_29_38_89
  next => exact off_0_2_12_29_38_95
  next => exact off_0_2_12_29_38_97
  next => exact off_0_2_12_29_38_98
  next => exact off_0_2_12_29_38_99
  next => exact off_0_2_12_29_38_104
  next => exact off_0_2_12_29_38_106
  next => exact off_0_2_12_29_38_107
  next => exact off_0_2_12_29_38_108

theorem off_0_2_12_29_40_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,40,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_40 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [40,29,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [40,29,12,2,0] [72,93,99,100,101,102,103,104] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_29_40_72
  next => exact off_0_2_12_29_40_93
  next => exact off_0_2_12_29_40_99
  next => exact off_0_2_12_29_40_100
  next => exact off_0_2_12_29_40_101
  next => exact off_0_2_12_29_40_102
  next => exact off_0_2_12_29_40_103
  next => exact off_0_2_12_29_40_104

theorem off_0_2_12_29_42 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [42,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_45 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [45,29,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_29_45
