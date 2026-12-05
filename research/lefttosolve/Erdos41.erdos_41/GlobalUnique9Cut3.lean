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

theorem off_0_3_4_13 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [13,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_15 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [15,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,4,3,0]=true := by
  decide +kernel

theorem off_0_3_4 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [4,3,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [4,3,0] [13,14,15,16,17,18,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4_13
  next => exact off_0_3_4_14
  next => exact off_0_3_4_15
  next => exact off_0_3_4_16
  next => exact off_0_3_4_17
  next => exact off_0_3_4_18
  next => exact off_0_3_4_19
  next => exact off_0_3_4_20
  next => exact off_0_3_4_21
  next => exact off_0_3_4_22
  next => exact off_0_3_4_23
  next => exact off_0_3_4_24

theorem off_0_3_5_14 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [14,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_17 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [17,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_18 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [18,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_21 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [21,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,5,3,0]=true := by
  decide +kernel

theorem off_0_3_5 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [5,3,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [5,3,0] [14,16,17,18,19,20,21,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_5_14
  next => exact off_0_3_5_16
  next => exact off_0_3_5_17
  next => exact off_0_3_5_18
  next => exact off_0_3_5_19
  next => exact off_0_3_5_20
  next => exact off_0_3_5_21
  next => exact off_0_3_5_22
  next => exact off_0_3_5_23
  next => exact off_0_3_5_24

theorem off_0_3_7_12 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [12,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_16 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [16,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_19 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [19,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_20 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [20,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_22 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [22,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_23 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [23,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7_24 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 5 4 [24,7,3,0]=true := by
  decide +kernel

theorem off_0_3_7 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [7,3,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 5 3 [7,3,0] [12,16,19,20,22,23,24] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_7_12
  next => exact off_0_3_7_16
  next => exact off_0_3_7_19
  next => exact off_0_3_7_20
  next => exact off_0_3_7_22
  next => exact off_0_3_7_23
  next => exact off_0_3_7_24

theorem off_0_3_8 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [8,3,0]=true := by
  decide +kernel

theorem off_0_3_10 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 6 3 [10,3,0]=true := by
  decide +kernel

theorem off_0_3 : FrontierCachedSearch.run 278 (fun i => 278*i^3/729) 7 2 [3,0]=true := by
  apply FrontierCachedSplit.children 278 (fun i => 278*i^3/729) 6 2 [3,0] [4,5,7,8,10] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  next => exact off_0_3_4
  next => exact off_0_3_5
  next => exact off_0_3_7
  next => exact off_0_3_8
  next => exact off_0_3_10

end Erdos41.GlobalUnique9Certificate
#print axioms Erdos41.GlobalUnique9Certificate.off_0_3
