module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [4,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [4,3,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_13
  next => exact part_0_3_4_14
  next => exact part_0_3_4_15
  next => exact part_0_3_4_16
  next => exact part_0_3_4_17
  next => exact part_0_3_4_18
  next => exact part_0_3_4_19
  next => exact part_0_3_4_20
  next => exact part_0_3_4_21
  next => exact part_0_3_4_22
  next => exact part_0_3_4_23
  next => exact part_0_3_4_24
  next => exact part_0_3_4_25
  next => exact part_0_3_4_26

theorem part_0_3_5_14 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [5,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [5,3,0] [14,16,17,18,19,20,21,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_14
  next => exact part_0_3_5_16
  next => exact part_0_3_5_17
  next => exact part_0_3_5_18
  next => exact part_0_3_5_19
  next => exact part_0_3_5_20
  next => exact part_0_3_5_21
  next => exact part_0_3_5_22
  next => exact part_0_3_5_23
  next => exact part_0_3_5_24
  next => exact part_0_3_5_25
  next => exact part_0_3_5_26

theorem part_0_3_7_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [7,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [7,3,0] [12,16,19,20,22,23,24,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_12
  next => exact part_0_3_7_16
  next => exact part_0_3_7_19
  next => exact part_0_3_7_20
  next => exact part_0_3_7_22
  next => exact part_0_3_7_23
  next => exact part_0_3_7_24
  next => exact part_0_3_7_25
  next => exact part_0_3_7_26

theorem part_0_3_8_15 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [8,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [8,3,0] [15,17,20,22,23,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_15
  next => exact part_0_3_8_17
  next => exact part_0_3_8_20
  next => exact part_0_3_8_22
  next => exact part_0_3_8_23
  next => exact part_0_3_8_25
  next => exact part_0_3_8_26

theorem part_0_3_10_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_22 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [22,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [10,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [10,3,0] [11,12,18,19,21,22,25,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_11
  next => exact part_0_3_10_12
  next => exact part_0_3_10_18
  next => exact part_0_3_10_19
  next => exact part_0_3_10_21
  next => exact part_0_3_10_22
  next => exact part_0_3_10_25
  next => exact part_0_3_10_26

theorem part_0_3_11_12 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_21 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [21,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_23 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [23,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 6 4 [26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 7 3 [11,3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 6 3 [11,3,0] [12,13,18,20,21,23,24,26] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_12
  next => exact part_0_3_11_13
  next => exact part_0_3_11_18
  next => exact part_0_3_11_20
  next => exact part_0_3_11_21
  next => exact part_0_3_11_23
  next => exact part_0_3_11_24
  next => exact part_0_3_11_26

theorem part_0_3 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 8 2 [3,0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 7 2 [3,0] [4,5,7,8,10,11] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4
  next => exact part_0_3_5
  next => exact part_0_3_7
  next => exact part_0_3_8
  next => exact part_0_3_10
  next => exact part_0_3_11

end Erdos41.GlobalRank10Certificate
#print axioms Erdos41.GlobalRank10Certificate.part_0_3
