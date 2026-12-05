module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_4_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_13
  next => exact part_0_1_4_14
  next => exact part_0_1_4_15
  next => exact part_0_1_4_16
  next => exact part_0_1_4_17
  next => exact part_0_1_4_18
  next => exact part_0_1_4_19
  next => exact part_0_1_4_20
  next => exact part_0_1_4_21
  next => exact part_0_1_4_22
  next => exact part_0_1_4_23
  next => exact part_0_1_4_24
  next => exact part_0_1_4_25
  next => exact part_0_1_4_26

theorem part_0_1_5_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [5,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [5,1,0] [12,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_12
  next => exact part_0_1_5_16
  next => exact part_0_1_5_17
  next => exact part_0_1_5_18
  next => exact part_0_1_5_19
  next => exact part_0_1_5_20
  next => exact part_0_1_5_21
  next => exact part_0_1_5_22
  next => exact part_0_1_5_23
  next => exact part_0_1_5_24
  next => exact part_0_1_5_25
  next => exact part_0_1_5_26

theorem part_0_1_6_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [6,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [6,1,0] [14,15,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_14
  next => exact part_0_1_6_15
  next => exact part_0_1_6_19
  next => exact part_0_1_6_20
  next => exact part_0_1_6_21
  next => exact part_0_1_6_22
  next => exact part_0_1_6_23
  next => exact part_0_1_6_24
  next => exact part_0_1_6_25
  next => exact part_0_1_6_26

theorem part_0_1_7_11_30 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [30,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_34 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [34,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_35 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [35,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_36 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [36,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_37 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [37,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_38 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [38,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_39 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [39,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_40 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [40,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_41 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [41,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_42 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [42,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_43 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [43,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_44 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [44,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_45 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [45,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_46 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [46,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_47 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [47,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_48 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [48,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_49 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [49,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_50 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [50,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_51 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [51,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_52 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 5 5 [52,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [11,7,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 5 4 [11,7,1,0] [30,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_11_30
  next => exact part_0_1_7_11_34
  next => exact part_0_1_7_11_35
  next => exact part_0_1_7_11_36
  next => exact part_0_1_7_11_37
  next => exact part_0_1_7_11_38
  next => exact part_0_1_7_11_39
  next => exact part_0_1_7_11_40
  next => exact part_0_1_7_11_41
  next => exact part_0_1_7_11_42
  next => exact part_0_1_7_11_43
  next => exact part_0_1_7_11_44
  next => exact part_0_1_7_11_45
  next => exact part_0_1_7_11_46
  next => exact part_0_1_7_11_47
  next => exact part_0_1_7_11_48
  next => exact part_0_1_7_11_49
  next => exact part_0_1_7_11_50
  next => exact part_0_1_7_11_51
  next => exact part_0_1_7_11_52

theorem part_0_1_7_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [7,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [7,1,0] [11,16,17,18,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_11
  next => exact part_0_1_7_16
  next => exact part_0_1_7_17
  next => exact part_0_1_7_18
  next => exact part_0_1_7_22
  next => exact part_0_1_7_23
  next => exact part_0_1_7_24
  next => exact part_0_1_7_25
  next => exact part_0_1_7_26

theorem part_0_1_8_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [8,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [8,1,0] [11,13,18,19,20,21,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_11
  next => exact part_0_1_8_13
  next => exact part_0_1_8_18
  next => exact part_0_1_8_19
  next => exact part_0_1_8_20
  next => exact part_0_1_8_21
  next => exact part_0_1_8_25
  next => exact part_0_1_8_26

theorem part_0_1_9_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [9,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [9,1,0] [12,14,15,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_12
  next => exact part_0_1_9_14
  next => exact part_0_1_9_15
  next => exact part_0_1_9_20
  next => exact part_0_1_9_21
  next => exact part_0_1_9_22
  next => exact part_0_1_9_23
  next => exact part_0_1_9_24

theorem part_0_1_10_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [10,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [10,1,0] [13,14,16,17,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_13
  next => exact part_0_1_10_14
  next => exact part_0_1_10_16
  next => exact part_0_1_10_17
  next => exact part_0_1_10_22
  next => exact part_0_1_10_23
  next => exact part_0_1_10_24
  next => exact part_0_1_10_25
  next => exact part_0_1_10_26

theorem part_0_1_11_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [11,1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [11,1,0] [14,15,17,18,19,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_14
  next => exact part_0_1_11_15
  next => exact part_0_1_11_17
  next => exact part_0_1_11_18
  next => exact part_0_1_11_19
  next => exact part_0_1_11_24
  next => exact part_0_1_11_25
  next => exact part_0_1_11_26

theorem part_0_1 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 8 2 [1,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 7 2 [1,0] [4,5,6,7,8,9,10,11] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4
  next => exact part_0_1_5
  next => exact part_0_1_6
  next => exact part_0_1_7
  next => exact part_0_1_8
  next => exact part_0_1_9
  next => exact part_0_1_10
  next => exact part_0_1_11

end Erdos41.GlobalRank10Certificate
#print axioms Erdos41.GlobalRank10Certificate.part_0_1
