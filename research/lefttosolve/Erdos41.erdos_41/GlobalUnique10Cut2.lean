module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalUnique10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_2_5_14_27 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [27,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_116 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [116,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_117 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [117,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_119 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [119,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_120 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [120,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_129 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [129,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_130 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [130,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_132 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [132,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_133 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [133,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_135 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [135,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_138 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [138,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_140 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [140,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_142 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [142,47,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_47_143_213 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 2 8 [213,143,47,34,14,5,2,0]=true := by
  decide +kernel

theorem next_0_2_5_14_34_47_143_215_303 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 0 9 [303,215,143,47,34,14,5,2,0] 406=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 0 9 [303,215,143,47,34,14,5,2,0] [] 406 (by decide +kernel)
  decide

theorem next_0_2_5_14_34_47_143_215 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 1 8 [215,143,47,34,14,5,2,0] 303=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 1 8 [215,143,47,34,14,5,2,0] [] 303 (by decide +kernel)
  decide

theorem next_0_2_5_14_34_47_143 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 2 7 [143,47,34,14,5,2,0] 215=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 2 7 [143,47,34,14,5,2,0] [213] 215 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact off_0_2_5_14_34_47_143_213

theorem off_0_2_5_14_34_47_144 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 3 7 [144,47,34,14,5,2,0]=true := by
  decide +kernel

theorem next_0_2_5_14_34_47 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 3 6 [47,34,14,5,2,0] 143=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 3 6 [47,34,14,5,2,0] [116,117,119,120,129,130,132,133,135,138,140,142,144] 143 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_5_14_34_47_116
  next => exact off_0_2_5_14_34_47_117
  next => exact off_0_2_5_14_34_47_119
  next => exact off_0_2_5_14_34_47_120
  next => exact off_0_2_5_14_34_47_129
  next => exact off_0_2_5_14_34_47_130
  next => exact off_0_2_5_14_34_47_132
  next => exact off_0_2_5_14_34_47_133
  next => exact off_0_2_5_14_34_47_135
  next => exact off_0_2_5_14_34_47_138
  next => exact off_0_2_5_14_34_47_140
  next => exact off_0_2_5_14_34_47_142
  next => exact off_0_2_5_14_34_47_144

theorem off_0_2_5_14_34_67 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [67,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_76 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [76,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_79 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [79,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_81 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [81,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_84 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [84,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_85 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [85,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_87 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [87,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_89 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [89,34,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_34_90 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 4 6 [90,34,14,5,2,0]=true := by
  decide +kernel

theorem next_0_2_5_14_34 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 4 5 [34,14,5,2,0] 47=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 4 5 [34,14,5,2,0] [67,76,79,81,84,85,87,89,90] 47 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_5_14_34_67
  next => exact off_0_2_5_14_34_76
  next => exact off_0_2_5_14_34_79
  next => exact off_0_2_5_14_34_81
  next => exact off_0_2_5_14_34_84
  next => exact off_0_2_5_14_34_85
  next => exact off_0_2_5_14_34_87
  next => exact off_0_2_5_14_34_89
  next => exact off_0_2_5_14_34_90

theorem off_0_2_5_14_36 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [36,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_39 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [39,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_41 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [41,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_43 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [43,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_44 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [44,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_45 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [45,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_46 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [46,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_47 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [47,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_48 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [48,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_49 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [49,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_50 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [50,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_51 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [51,14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_14_52 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 5 5 [52,14,5,2,0]=true := by
  decide +kernel

theorem next_0_2_5_14 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 5 4 [14,5,2,0] 34=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 5 4 [14,5,2,0] [27,36,39,41,43,44,45,46,47,48,49,50,51,52] 34 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_5_14_27
  next => exact off_0_2_5_14_36
  next => exact off_0_2_5_14_39
  next => exact off_0_2_5_14_41
  next => exact off_0_2_5_14_43
  next => exact off_0_2_5_14_44
  next => exact off_0_2_5_14_45
  next => exact off_0_2_5_14_46
  next => exact off_0_2_5_14_47
  next => exact off_0_2_5_14_48
  next => exact off_0_2_5_14_49
  next => exact off_0_2_5_14_50
  next => exact off_0_2_5_14_51
  next => exact off_0_2_5_14_52

theorem off_0_2_5_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,5,2,0]=true := by
  decide +kernel

theorem next_0_2_5 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 6 3 [5,2,0] 14=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 6 3 [5,2,0] [16,17,18,19,20,21,22,23,24,25,26] 14 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_5_16
  next => exact off_0_2_5_17
  next => exact off_0_2_5_18
  next => exact off_0_2_5_19
  next => exact off_0_2_5_20
  next => exact off_0_2_5_21
  next => exact off_0_2_5_22
  next => exact off_0_2_5_23
  next => exact off_0_2_5_24
  next => exact off_0_2_5_25
  next => exact off_0_2_5_26

theorem off_0_2_7_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_18 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [18,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_20 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [20,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [7,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [7,2,0] [13,15,18,20,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_7_13
  next => exact off_0_2_7_15
  next => exact off_0_2_7_18
  next => exact off_0_2_7_20
  next => exact off_0_2_7_22
  next => exact off_0_2_7_23
  next => exact off_0_2_7_24
  next => exact off_0_2_7_25
  next => exact off_0_2_7_26

theorem off_0_2_8_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [8,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [8,2,0] [13,15,17,19,21,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_8_13
  next => exact off_0_2_8_15
  next => exact off_0_2_8_17
  next => exact off_0_2_8_19
  next => exact off_0_2_8_21
  next => exact off_0_2_8_23
  next => exact off_0_2_8_25
  next => exact off_0_2_8_26

theorem off_0_2_9_12 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [12,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_15 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [15,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_22 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [22,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [9,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [9,2,0] [12,15,17,19,21,22,24,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_9_12
  next => exact off_0_2_9_15
  next => exact off_0_2_9_17
  next => exact off_0_2_9_19
  next => exact off_0_2_9_21
  next => exact off_0_2_9_22
  next => exact off_0_2_9_24
  next => exact off_0_2_9_26

theorem off_0_2_10_13 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [13,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_24 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [24,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,10,2,0]=true := by
  decide +kernel

theorem off_0_2_10 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [10,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [10,2,0] [13,17,19,21,23,24,25] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_10_13
  next => exact off_0_2_10_17
  next => exact off_0_2_10_19
  next => exact off_0_2_10_21
  next => exact off_0_2_10_23
  next => exact off_0_2_10_24
  next => exact off_0_2_10_25

theorem off_0_2_11_14 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [14,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_16 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [16,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_17 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [17,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_19 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [19,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_21 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [21,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_23 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [23,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_25 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [25,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11_26 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 6 4 [26,11,2,0]=true := by
  decide +kernel

theorem off_0_2_11 : FrontierCachedSearch.run 419 (fun i => 215*i^3/512) 7 3 [11,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => 215*i^3/512) 6 3 [11,2,0] [14,16,17,19,21,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_11_14
  next => exact off_0_2_11_16
  next => exact off_0_2_11_17
  next => exact off_0_2_11_19
  next => exact off_0_2_11_21
  next => exact off_0_2_11_23
  next => exact off_0_2_11_25
  next => exact off_0_2_11_26

theorem next_0_2 : FrontierUniquePath.alternatives 419 (fun i => 215*i^3/512) 7 2 [2,0] 5=true := by
  apply FrontierUniquePath.of_children 419 (fun i => 215*i^3/512) 7 2 [2,0] [7,8,9,10,11] 5 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_7
  next => exact off_0_2_8
  next => exact off_0_2_9
  next => exact off_0_2_10
  next => exact off_0_2_11

end Erdos41.GlobalUnique10Certificate
#print axioms Erdos41.GlobalUnique10Certificate.next_0_2
