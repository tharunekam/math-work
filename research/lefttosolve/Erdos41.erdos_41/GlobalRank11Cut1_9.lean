module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_9Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_9_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,9,1,0] [28,37,41,46,47,49,50,54,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_22_28
  next => exact part_0_1_9_22_37
  next => exact part_0_1_9_22_41
  next => exact part_0_1_9_22_46
  next => exact part_0_1_9_22_47
  next => exact part_0_1_9_22_49
  next => exact part_0_1_9_22_50
  next => exact part_0_1_9_22_54
  next => exact part_0_1_9_22_55
  next => exact part_0_1_9_22_58

theorem part_0_1_9_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,9,1,0] [35,42,43,48,49,50,52,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_23_35
  next => exact part_0_1_9_23_42
  next => exact part_0_1_9_23_43
  next => exact part_0_1_9_23_48
  next => exact part_0_1_9_23_49
  next => exact part_0_1_9_23_50
  next => exact part_0_1_9_23_52
  next => exact part_0_1_9_23_56
  next => exact part_0_1_9_23_57
  next => exact part_0_1_9_23_58

theorem part_0_1_9_24_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,9,1,0] [29,35,37,43,44,45,50,51,52,53,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_24_29
  next => exact part_0_1_9_24_35
  next => exact part_0_1_9_24_37
  next => exact part_0_1_9_24_43
  next => exact part_0_1_9_24_44
  next => exact part_0_1_9_24_45
  next => exact part_0_1_9_24_50
  next => exact part_0_1_9_24_51
  next => exact part_0_1_9_24_52
  next => exact part_0_1_9_24_53
  next => exact part_0_1_9_24_58

theorem part_0_1_9_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [9,1,0] [12,14,15,20,21,22,23,24,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_12
  next => exact part_0_1_9_14
  next => exact part_0_1_9_15
  next => exact part_0_1_9_20
  next => exact part_0_1_9_21
  next => exact part_0_1_9_22
  next => exact part_0_1_9_23
  next => exact part_0_1_9_24
  next => exact part_0_1_9_28
  next => exact part_0_1_9_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_9
