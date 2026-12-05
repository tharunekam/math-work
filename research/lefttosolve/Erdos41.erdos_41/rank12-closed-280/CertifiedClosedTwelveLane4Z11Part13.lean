module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part12

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_21_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,21,11,4,0] [72,76,82,83,88,92,93,94,97,98,99,101,102,104,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_37_72
  next => exact off_0_4_11_21_37_76
  next => exact off_0_4_11_21_37_82
  next => exact off_0_4_11_21_37_83
  next => exact off_0_4_11_21_37_88
  next => exact off_0_4_11_21_37_92
  next => exact off_0_4_11_21_37_93
  next => exact off_0_4_11_21_37_94
  next => exact off_0_4_11_21_37_97
  next => exact off_0_4_11_21_37_98
  next => exact off_0_4_11_21_37_99
  next => exact off_0_4_11_21_37_101
  next => exact off_0_4_11_21_37_102
  next => exact off_0_4_11_21_37_104
  next => exact off_0_4_11_21_37_105
  next => exact off_0_4_11_21_37_106
  next => exact off_0_4_11_21_37_108

theorem off_0_4_11_21_40_56_134 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [134,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_135 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [135,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_138 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [138,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_139 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [139,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_140 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [140,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_142 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [142,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_145 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [145,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_149 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [149,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_150 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [150,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_151 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [151,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_154 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [154,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_155 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [155,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_156 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [156,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_158 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [158,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_159 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [159,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_161 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [161,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_162 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [162,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_163 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [163,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_165 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [165,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_166 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [166,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_167 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [167,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_169 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [169,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_170 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [170,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56_171 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 5 7 [171,56,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_56 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [56,40,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 5 6 [56,40,21,11,4,0] [134,135,138,139,140,142,145,149,150,151,154,155,156,158,159,161,162,163,165,166,167,169,170,171] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_40_56_134
  next => exact off_0_4_11_21_40_56_135
  next => exact off_0_4_11_21_40_56_138
  next => exact off_0_4_11_21_40_56_139
  next => exact off_0_4_11_21_40_56_140
  next => exact off_0_4_11_21_40_56_142
  next => exact off_0_4_11_21_40_56_145
  next => exact off_0_4_11_21_40_56_149
  next => exact off_0_4_11_21_40_56_150
  next => exact off_0_4_11_21_40_56_151
  next => exact off_0_4_11_21_40_56_154
  next => exact off_0_4_11_21_40_56_155
  next => exact off_0_4_11_21_40_56_156
  next => exact off_0_4_11_21_40_56_158
  next => exact off_0_4_11_21_40_56_159
  next => exact off_0_4_11_21_40_56_161
  next => exact off_0_4_11_21_40_56_162
  next => exact off_0_4_11_21_40_56_163
  next => exact off_0_4_11_21_40_56_165
  next => exact off_0_4_11_21_40_56_166
  next => exact off_0_4_11_21_40_56_167
  next => exact off_0_4_11_21_40_56_169
  next => exact off_0_4_11_21_40_56_170
  next => exact off_0_4_11_21_40_56_171

theorem off_0_4_11_21_40_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_77 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [77,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,40,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_40 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [40,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [40,21,11,4,0] [56,75,77,81,85,89,92,94,96,100,102,103,104,106,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_40_56
  next => exact off_0_4_11_21_40_75
  next => exact off_0_4_11_21_40_77
  next => exact off_0_4_11_21_40_81
  next => exact off_0_4_11_21_40_85
  next => exact off_0_4_11_21_40_89
  next => exact off_0_4_11_21_40_92
  next => exact off_0_4_11_21_40_94
  next => exact off_0_4_11_21_40_96
  next => exact off_0_4_11_21_40_100
  next => exact off_0_4_11_21_40_102
  next => exact off_0_4_11_21_40_103
  next => exact off_0_4_11_21_40_104
  next => exact off_0_4_11_21_40_106
  next => exact off_0_4_11_21_40_107
  next => exact off_0_4_11_21_40_108

theorem off_0_4_11_21_44_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,44,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_44 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [44,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [44,21,11,4,0] [79,83,85,89,93,96,97,102,103,104,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_44_79
  next => exact off_0_4_11_21_44_83
  next => exact off_0_4_11_21_44_85
  next => exact off_0_4_11_21_44_89
  next => exact off_0_4_11_21_44_93
  next => exact off_0_4_11_21_44_96
  next => exact off_0_4_11_21_44_97
  next => exact off_0_4_11_21_44_102
  next => exact off_0_4_11_21_44_103
  next => exact off_0_4_11_21_44_104
  next => exact off_0_4_11_21_44_106
  next => exact off_0_4_11_21_44_108

theorem off_0_4_11_21_47_70 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [70,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,47,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_47 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [47,21,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [47,21,11,4,0] [70,82,88,91,92,95,96,102,103,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_21_47_70
  next => exact off_0_4_11_21_47_82
  next => exact off_0_4_11_21_47_88
  next => exact off_0_4_11_21_47_91
  next => exact off_0_4_11_21_47_92
  next => exact off_0_4_11_21_47_95
  next => exact off_0_4_11_21_47_96
  next => exact off_0_4_11_21_47_102
  next => exact off_0_4_11_21_47_103
  next => exact off_0_4_11_21_47_106
  next => exact off_0_4_11_21_47_108

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_21_47
