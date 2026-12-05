module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part18

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_28_39 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [39,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [39,28,12,2,0] [73,85,96,97,98,99,100,101,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_39_73
  next => exact off_0_2_12_28_39_85
  next => exact off_0_2_12_28_39_96
  next => exact off_0_2_12_28_39_97
  next => exact off_0_2_12_28_39_98
  next => exact off_0_2_12_28_39_99
  next => exact off_0_2_12_28_39_100
  next => exact off_0_2_12_28_39_101
  next => exact off_0_2_12_28_39_107
  next => exact off_0_2_12_28_39_108

theorem off_0_2_12_28_43_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,43,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_43 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [43,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [43,28,12,2,0] [77,78,91,92,93,103,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_43_77
  next => exact off_0_2_12_28_43_78
  next => exact off_0_2_12_28_43_91
  next => exact off_0_2_12_28_43_92
  next => exact off_0_2_12_28_43_93
  next => exact off_0_2_12_28_43_103
  next => exact off_0_2_12_28_43_104
  next => exact off_0_2_12_28_43_106
  next => exact off_0_2_12_28_43_107
  next => exact off_0_2_12_28_43_108

theorem off_0_2_12_28_45 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [45,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,47,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,28,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,28,12,2,0] [62,74,81,86,88,93,95,97,100,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_28_47_62
  next => exact off_0_2_12_28_47_74
  next => exact off_0_2_12_28_47_81
  next => exact off_0_2_12_28_47_86
  next => exact off_0_2_12_28_47_88
  next => exact off_0_2_12_28_47_93
  next => exact off_0_2_12_28_47_95
  next => exact off_0_2_12_28_47_97
  next => exact off_0_2_12_28_47_100
  next => exact off_0_2_12_28_47_105
  next => exact off_0_2_12_28_47_107

theorem off_0_2_12_28_49 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [49,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_51 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [51,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_53 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [53,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,28,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_28_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,28,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_28_57
