module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath

@[expose] public section
namespace Erdos41.GlobalUnique9Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_1_4_13 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [13,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,4,1,0]=true := by
  decide +kernel

theorem off_0_1_4 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4_13
  next => exact off_0_1_4_14
  next => exact off_0_1_4_15
  next => exact off_0_1_4_16
  next => exact off_0_1_4_17
  next => exact off_0_1_4_18
  next => exact off_0_1_4_19
  next => exact off_0_1_4_20
  next => exact off_0_1_4_21
  next => exact off_0_1_4_22
  next => exact off_0_1_4_23
  next => exact off_0_1_4_24

theorem off_0_1_5_12 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [12,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,5,1,0]=true := by
  decide +kernel

theorem off_0_1_5 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [5,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [5,1,0] [12,16,17,18,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_5_12
  next => exact off_0_1_5_16
  next => exact off_0_1_5_17
  next => exact off_0_1_5_18
  next => exact off_0_1_5_19
  next => exact off_0_1_5_20
  next => exact off_0_1_5_21
  next => exact off_0_1_5_22
  next => exact off_0_1_5_23
  next => exact off_0_1_5_24

theorem off_0_1_6_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,6,1,0]=true := by
  decide +kernel

theorem off_0_1_6 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [6,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [6,1,0] [14,15,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_6_14
  next => exact off_0_1_6_15
  next => exact off_0_1_6_19
  next => exact off_0_1_6_20
  next => exact off_0_1_6_21
  next => exact off_0_1_6_22
  next => exact off_0_1_6_23
  next => exact off_0_1_6_24

theorem off_0_1_7_11 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [11,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,7,1,0]=true := by
  decide +kernel

theorem off_0_1_7 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [7,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [7,1,0] [11,16,17,18,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_7_11
  next => exact off_0_1_7_16
  next => exact off_0_1_7_17
  next => exact off_0_1_7_18
  next => exact off_0_1_7_22
  next => exact off_0_1_7_23
  next => exact off_0_1_7_24

theorem off_0_1_8_11 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [11,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_13 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [13,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,8,1,0]=true := by
  decide +kernel

theorem off_0_1_8 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [8,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [8,1,0] [11,13,18,19,20,21] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_8_11
  next => exact off_0_1_8_13
  next => exact off_0_1_8_18
  next => exact off_0_1_8_19
  next => exact off_0_1_8_20
  next => exact off_0_1_8_21

theorem off_0_1_9_12 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [12,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,9,1,0]=true := by
  decide +kernel

theorem off_0_1_9 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [9,1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [9,1,0] [12,14,15,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_9_12
  next => exact off_0_1_9_14
  next => exact off_0_1_9_15
  next => exact off_0_1_9_20
  next => exact off_0_1_9_21
  next => exact off_0_1_9_22
  next => exact off_0_1_9_23
  next => exact off_0_1_9_24

theorem off_0_1_10 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [10,1,0]=true := by
  decide +kernel

theorem off_0_1 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 7 2 [1,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 6 2 [1,0] [4,5,6,7,8,9,10] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_1_4
  next => exact off_0_1_5
  next => exact off_0_1_6
  next => exact off_0_1_7
  next => exact off_0_1_8
  next => exact off_0_1_9
  next => exact off_0_1_10

end Erdos41.GlobalUnique9Certificate
#print axioms Erdos41.GlobalUnique9Certificate.off_0_1
