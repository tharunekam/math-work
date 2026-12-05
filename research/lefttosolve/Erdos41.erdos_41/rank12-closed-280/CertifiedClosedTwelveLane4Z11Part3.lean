module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part2

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_16_54_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,54,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_54 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [54,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [54,16,11,4,0] [67,83,84,89,91,94,95,98,105,106,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_54_67
  next => exact off_0_4_11_16_54_83
  next => exact off_0_4_11_16_54_84
  next => exact off_0_4_11_16_54_89
  next => exact off_0_4_11_16_54_91
  next => exact off_0_4_11_16_54_94
  next => exact off_0_4_11_16_54_95
  next => exact off_0_4_11_16_54_98
  next => exact off_0_4_11_16_54_105
  next => exact off_0_4_11_16_54_106
  next => exact off_0_4_11_16_54_107

theorem off_0_4_11_16_55_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,55,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_55 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [55,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [55,16,11,4,0] [68,80,81,84,85,86,91,93,96,97,100,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_55_68
  next => exact off_0_4_11_16_55_80
  next => exact off_0_4_11_16_55_81
  next => exact off_0_4_11_16_55_84
  next => exact off_0_4_11_16_55_85
  next => exact off_0_4_11_16_55_86
  next => exact off_0_4_11_16_55_91
  next => exact off_0_4_11_16_55_93
  next => exact off_0_4_11_16_55_96
  next => exact off_0_4_11_16_55_97
  next => exact off_0_4_11_16_55_100
  next => exact off_0_4_11_16_55_107
  next => exact off_0_4_11_16_55_108

theorem off_0_4_11_16_56_69 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [69,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_86 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [86,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,56,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [56,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [56,16,11,4,0] [69,81,86,87,93,95,98,99,102] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_56_69
  next => exact off_0_4_11_16_56_81
  next => exact off_0_4_11_16_56_86
  next => exact off_0_4_11_16_56_87
  next => exact off_0_4_11_16_56_93
  next => exact off_0_4_11_16_56_95
  next => exact off_0_4_11_16_56_98
  next => exact off_0_4_11_16_56_99
  next => exact off_0_4_11_16_56_102

theorem off_0_4_11_16_57 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [57,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_71 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [71,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,58,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_58 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [58,16,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [58,16,11,4,0] [71,83,91,92,97,99,102,103,106] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_16_58_71
  next => exact off_0_4_11_16_58_83
  next => exact off_0_4_11_16_58_91
  next => exact off_0_4_11_16_58_92
  next => exact off_0_4_11_16_58_97
  next => exact off_0_4_11_16_58_99
  next => exact off_0_4_11_16_58_102
  next => exact off_0_4_11_16_58_103
  next => exact off_0_4_11_16_58_106

theorem off_0_4_11_16_59_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,59,16,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_16_59_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,59,16,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_16_59_108
