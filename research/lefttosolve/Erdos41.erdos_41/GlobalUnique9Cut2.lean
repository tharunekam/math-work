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

theorem off_0_2_5_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,5,2,0]=true := by
  decide +kernel

theorem off_0_2_5 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [5,2,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [5,2,0] [14,16,17,18,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_5_14
  next => exact off_0_2_5_16
  next => exact off_0_2_5_17
  next => exact off_0_2_5_18
  next => exact off_0_2_5_19
  next => exact off_0_2_5_20
  next => exact off_0_2_5_21
  next => exact off_0_2_5_22
  next => exact off_0_2_5_23
  next => exact off_0_2_5_24

theorem off_0_2_7_13 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [13,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,7,2,0]=true := by
  decide +kernel

theorem off_0_2_7 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [7,2,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [7,2,0] [13,15,18,20,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_7_13
  next => exact off_0_2_7_15
  next => exact off_0_2_7_18
  next => exact off_0_2_7_20
  next => exact off_0_2_7_22
  next => exact off_0_2_7_23
  next => exact off_0_2_7_24

theorem off_0_2_8_13 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [13,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_30 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 4 5 [30,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_39 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 4 5 [39,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_41 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 4 5 [41,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_43 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 4 5 [43,21,8,2,0]=true := by
  decide +kernel

theorem next_0_2_8_21_45_54_122_194 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 0 8 [194,122,54,45,21,8,2,0] 278=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 0 8 [194,122,54,45,21,8,2,0] [] 278 (by decide +kernel)
  decide

theorem next_0_2_8_21_45_54_122 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 1 7 [122,54,45,21,8,2,0] 194=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 1 7 [122,54,45,21,8,2,0] [] 194 (by decide +kernel)
  decide

theorem off_0_2_8_21_45_54_126 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 2 7 [126,54,45,21,8,2,0]=true := by
  decide +kernel

theorem next_0_2_8_21_45_54 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 2 6 [54,45,21,8,2,0] 122=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 2 6 [54,45,21,8,2,0] [126] 122 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  subst x
  exact off_0_2_8_21_45_54_126

theorem off_0_2_8_21_45_65 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 3 6 [65,45,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_45_73 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 3 6 [73,45,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_45_78 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 3 6 [78,45,21,8,2,0]=true := by
  decide +kernel

theorem off_0_2_8_21_45_81 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 3 6 [81,45,21,8,2,0]=true := by
  decide +kernel

theorem next_0_2_8_21_45 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 3 5 [45,21,8,2,0] 54=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 3 5 [45,21,8,2,0] [65,73,78,81] 54 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact off_0_2_8_21_45_65
  next => exact off_0_2_8_21_45_73
  next => exact off_0_2_8_21_45_78
  next => exact off_0_2_8_21_45_81

theorem next_0_2_8_21 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 4 4 [21,8,2,0] 45=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 4 4 [21,8,2,0] [30,39,41,43] 45 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact off_0_2_8_21_30
  next => exact off_0_2_8_21_39
  next => exact off_0_2_8_21_41
  next => exact off_0_2_8_21_43

theorem off_0_2_8_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,8,2,0]=true := by
  decide +kernel

theorem next_0_2_8 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 5 3 [8,2,0] 21=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 5 3 [8,2,0] [13,15,17,19,23] 21 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_8_13
  next => exact off_0_2_8_15
  next => exact off_0_2_8_17
  next => exact off_0_2_8_19
  next => exact off_0_2_8_23

theorem off_0_2_9_12 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [12,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,9,2,0]=true := by
  decide +kernel

theorem off_0_2_9 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [9,2,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [9,2,0] [12,15,17,19,21,22,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_2_9_12
  next => exact off_0_2_9_15
  next => exact off_0_2_9_17
  next => exact off_0_2_9_19
  next => exact off_0_2_9_21
  next => exact off_0_2_9_22
  next => exact off_0_2_9_24

theorem off_0_2_10 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [10,2,0]=true := by
  decide +kernel

theorem next_0_2 : FrontierUniquePath.alternatives 278 (fun i => 278*i^3/729) 6 2 [2,0] 8=true := by
  apply FrontierUniquePath.of_children 278 (fun i => 278*i^3/729) 6 2 [2,0] [5,7,9,10] 8 (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  next => exact off_0_2_5
  next => exact off_0_2_7
  next => exact off_0_2_9
  next => exact off_0_2_10

end Erdos41.GlobalUnique9Certificate
#print axioms Erdos41.GlobalUnique9Certificate.next_0_2
