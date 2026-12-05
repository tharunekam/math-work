module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part20

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_29_47_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [50,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,47,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,29,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,29,12,2,0] [50,79,89,95,97,98,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_29_47_50
  next => exact off_0_2_12_29_47_79
  next => exact off_0_2_12_29_47_89
  next => exact off_0_2_12_29_47_95
  next => exact off_0_2_12_29_47_97
  next => exact off_0_2_12_29_47_98
  next => exact off_0_2_12_29_47_107
  next => exact off_0_2_12_29_47_108

theorem off_0_2_12_29_50 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [50,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_52 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [52,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,29,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_29_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,29,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_29_61
