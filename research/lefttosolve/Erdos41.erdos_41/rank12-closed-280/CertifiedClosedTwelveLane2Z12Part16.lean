module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane2Z12Part15

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_12_27_38_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,38,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_38 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [38,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [38,27,12,2,0] [70,71,82,83,93,94,95,96,97,98,104,105,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_38_70
  next => exact off_0_2_12_27_38_71
  next => exact off_0_2_12_27_38_82
  next => exact off_0_2_12_27_38_83
  next => exact off_0_2_12_27_38_93
  next => exact off_0_2_12_27_38_94
  next => exact off_0_2_12_27_38_95
  next => exact off_0_2_12_27_38_96
  next => exact off_0_2_12_27_38_97
  next => exact off_0_2_12_27_38_98
  next => exact off_0_2_12_27_38_104
  next => exact off_0_2_12_27_38_105
  next => exact off_0_2_12_27_38_106
  next => exact off_0_2_12_27_38_107
  next => exact off_0_2_12_27_38_108

theorem off_0_2_12_27_43_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,43,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_43 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [43,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [43,27,12,2,0] [87,91,92,103,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_43_87
  next => exact off_0_2_12_27_43_91
  next => exact off_0_2_12_27_43_92
  next => exact off_0_2_12_27_43_103
  next => exact off_0_2_12_27_43_104
  next => exact off_0_2_12_27_43_106
  next => exact off_0_2_12_27_43_107
  next => exact off_0_2_12_27_43_108

theorem off_0_2_12_27_45_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,45,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_45 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [45,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [45,27,12,2,0] [71,83,89,91,94,101,104,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_45_71
  next => exact off_0_2_12_27_45_83
  next => exact off_0_2_12_27_45_89
  next => exact off_0_2_12_27_45_91
  next => exact off_0_2_12_27_45_94
  next => exact off_0_2_12_27_45_101
  next => exact off_0_2_12_27_45_104
  next => exact off_0_2_12_27_45_107

theorem off_0_2_12_27_46_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,46,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_46 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [46,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [46,27,12,2,0] [72,74,87,89,91,93,97,101,103,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_46_72
  next => exact off_0_2_12_27_46_74
  next => exact off_0_2_12_27_46_87
  next => exact off_0_2_12_27_46_89
  next => exact off_0_2_12_27_46_91
  next => exact off_0_2_12_27_46_93
  next => exact off_0_2_12_27_46_97
  next => exact off_0_2_12_27_46_101
  next => exact off_0_2_12_27_46_103
  next => exact off_0_2_12_27_46_106
  next => exact off_0_2_12_27_46_108

theorem off_0_2_12_27_48_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [55,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,48,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_48 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [48,27,12,2,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [48,27,12,2,0] [55,76,80,89,91,93,95,97,101,103,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_12_27_48_55
  next => exact off_0_2_12_27_48_76
  next => exact off_0_2_12_27_48_80
  next => exact off_0_2_12_27_48_89
  next => exact off_0_2_12_27_48_91
  next => exact off_0_2_12_27_48_93
  next => exact off_0_2_12_27_48_95
  next => exact off_0_2_12_27_48_97
  next => exact off_0_2_12_27_48_101
  next => exact off_0_2_12_27_48_103
  next => exact off_0_2_12_27_48_107

theorem off_0_2_12_27_53_60 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [60,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,53,27,12,2,0]=true := by
  decide +kernel

theorem off_0_2_12_27_53_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,53,27,12,2,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_2_12_27_53_85
