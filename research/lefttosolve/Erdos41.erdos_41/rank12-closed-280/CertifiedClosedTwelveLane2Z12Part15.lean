module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part14

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_25_44_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,44,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,25,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [44,25,12,2,0] [72,83,85,87,91,93,97,102,103,104,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_25_44_72
  next => exact off_0_2_12_25_44_83
  next => exact off_0_2_12_25_44_85
  next => exact off_0_2_12_25_44_87
  next => exact off_0_2_12_25_44_91
  next => exact off_0_2_12_25_44_93
  next => exact off_0_2_12_25_44_97
  next => exact off_0_2_12_25_44_102
  next => exact off_0_2_12_25_44_103
  next => exact off_0_2_12_25_44_104
  next => exact off_0_2_12_25_44_106

theorem off_0_2_12_25_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,25,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_25 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [25,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [25,12,2,0] [41,42,43,44,53,54,55,56,57,59] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_25_41
  next => exact off_0_2_12_25_42
  next => exact off_0_2_12_25_43
  next => exact off_0_2_12_25_44
  next => exact off_0_2_12_25_53
  next => exact off_0_2_12_25_54
  next => exact off_0_2_12_25_55
  next => exact off_0_2_12_25_56
  next => exact off_0_2_12_25_57
  next => exact off_0_2_12_25_59

theorem off_0_2_12_27_38_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,38,27,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_27_38_96
