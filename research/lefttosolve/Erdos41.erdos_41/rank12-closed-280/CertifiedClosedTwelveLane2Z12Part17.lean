module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part16

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_27_53_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [53,27,12,2,0] [60,71,72,74,85,86,87,97,98,99,100,101] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_53_60
  next => exact off_0_2_12_27_53_71
  next => exact off_0_2_12_27_53_72
  next => exact off_0_2_12_27_53_74
  next => exact off_0_2_12_27_53_85
  next => exact off_0_2_12_27_53_86
  next => exact off_0_2_12_27_53_87
  next => exact off_0_2_12_27_53_97
  next => exact off_0_2_12_27_53_98
  next => exact off_0_2_12_27_53_99
  next => exact off_0_2_12_27_53_100
  next => exact off_0_2_12_27_53_101

theorem off_0_2_12_27_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [60,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [27,12,2,0] [38,43,45,46,48,53,55,58,59,60,61] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_38
  next => exact off_0_2_12_27_43
  next => exact off_0_2_12_27_45
  next => exact off_0_2_12_27_46
  next => exact off_0_2_12_27_48
  next => exact off_0_2_12_27_53
  next => exact off_0_2_12_27_55
  next => exact off_0_2_12_27_58
  next => exact off_0_2_12_27_59
  next => exact off_0_2_12_27_60
  next => exact off_0_2_12_27_61

theorem off_0_2_12_28_31_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,31,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_31_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,31,28,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_28_31_102
