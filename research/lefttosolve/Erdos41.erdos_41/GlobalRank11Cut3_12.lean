module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_12Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_12_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,12,3,0] [42,44,47,49,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_17_42
  next => exact part_0_3_12_17_44
  next => exact part_0_3_12_17_47
  next => exact part_0_3_12_17_49
  next => exact part_0_3_12_17_50
  next => exact part_0_3_12_17_52
  next => exact part_0_3_12_17_53
  next => exact part_0_3_12_17_54
  next => exact part_0_3_12_17_55
  next => exact part_0_3_12_17_56
  next => exact part_0_3_12_17_57
  next => exact part_0_3_12_17_58

theorem part_0_3_12_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,12,3,0] [26,39,45,48,49,52,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_22_26
  next => exact part_0_3_12_22_39
  next => exact part_0_3_12_22_45
  next => exact part_0_3_12_22_48
  next => exact part_0_3_12_22_49
  next => exact part_0_3_12_22_52
  next => exact part_0_3_12_22_55
  next => exact part_0_3_12_22_57
  next => exact part_0_3_12_22_58

theorem part_0_3_12_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,12,3,0] [28,39,42,48,50,51,53,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_23_28
  next => exact part_0_3_12_23_39
  next => exact part_0_3_12_23_42
  next => exact part_0_3_12_23_48
  next => exact part_0_3_12_23_50
  next => exact part_0_3_12_23_51
  next => exact part_0_3_12_23_53
  next => exact part_0_3_12_23_56

theorem part_0_3_12_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [12,3,0] [13,14,16,17,19,20,22,23,25,26,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_13
  next => exact part_0_3_12_14
  next => exact part_0_3_12_16
  next => exact part_0_3_12_17
  next => exact part_0_3_12_19
  next => exact part_0_3_12_20
  next => exact part_0_3_12_22
  next => exact part_0_3_12_23
  next => exact part_0_3_12_25
  next => exact part_0_3_12_26
  next => exact part_0_3_12_28
  next => exact part_0_3_12_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_12
