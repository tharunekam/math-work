module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [5,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [5,2,0] [14,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_14
  next => exact part_0_2_5_16
  next => exact part_0_2_5_17
  next => exact part_0_2_5_18
  next => exact part_0_2_5_19
  next => exact part_0_2_5_20
  next => exact part_0_2_5_21
  next => exact part_0_2_5_22
  next => exact part_0_2_5_23
  next => exact part_0_2_5_24
  next => exact part_0_2_5_25
  next => exact part_0_2_5_26

theorem part_0_2_7_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [7,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [7,2,0] [13,15,18,20,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_13
  next => exact part_0_2_7_15
  next => exact part_0_2_7_18
  next => exact part_0_2_7_20
  next => exact part_0_2_7_22
  next => exact part_0_2_7_23
  next => exact part_0_2_7_24
  next => exact part_0_2_7_25
  next => exact part_0_2_7_26

theorem part_0_2_8_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [8,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [8,2,0] [13,15,17,19,21,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_13
  next => exact part_0_2_8_15
  next => exact part_0_2_8_17
  next => exact part_0_2_8_19
  next => exact part_0_2_8_21
  next => exact part_0_2_8_23
  next => exact part_0_2_8_25
  next => exact part_0_2_8_26

theorem part_0_2_9_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [9,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [9,2,0] [12,15,17,19,21,22,24,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_12
  next => exact part_0_2_9_15
  next => exact part_0_2_9_17
  next => exact part_0_2_9_19
  next => exact part_0_2_9_21
  next => exact part_0_2_9_22
  next => exact part_0_2_9_24
  next => exact part_0_2_9_26

theorem part_0_2_10_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [10,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [10,2,0] [13,17,19,21,23,24,25] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_13
  next => exact part_0_2_10_17
  next => exact part_0_2_10_19
  next => exact part_0_2_10_21
  next => exact part_0_2_10_23
  next => exact part_0_2_10_24
  next => exact part_0_2_10_25

theorem part_0_2_11_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [11,2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [11,2,0] [14,16,17,19,21,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_14
  next => exact part_0_2_11_16
  next => exact part_0_2_11_17
  next => exact part_0_2_11_19
  next => exact part_0_2_11_21
  next => exact part_0_2_11_23
  next => exact part_0_2_11_25
  next => exact part_0_2_11_26

theorem part_0_2 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 8 2 [2,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 7 2 [2,0] [5,7,8,9,10,11] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5
  next => exact part_0_2_7
  next => exact part_0_2_8
  next => exact part_0_2_9
  next => exact part_0_2_10
  next => exact part_0_2_11

end Erdos41.GlobalRank10Certificate
#print axioms Erdos41.GlobalRank10Certificate.part_0_2
