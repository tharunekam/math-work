module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part22

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_30_43 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [43,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,30,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_30 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [30,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [30,12,2,0] [33,37,41,43,47,49,51,53,55,57,59,61] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_30_33
  next => exact off_0_2_12_30_37
  next => exact off_0_2_12_30_41
  next => exact off_0_2_12_30_43
  next => exact off_0_2_12_30_47
  next => exact off_0_2_12_30_49
  next => exact off_0_2_12_30_51
  next => exact off_0_2_12_30_53
  next => exact off_0_2_12_30_55
  next => exact off_0_2_12_30_57
  next => exact off_0_2_12_30_59
  next => exact off_0_2_12_30_61

theorem off_0_2_12_31_42_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,42,31,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_31_42_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,42,31,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_31_42_99
