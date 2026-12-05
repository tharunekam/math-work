module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_8Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_8_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,8,3,0] [23,34,37,40,42,43,45,48,51,53,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_22_23
  next => exact part_0_3_8_22_34
  next => exact part_0_3_8_22_37
  next => exact part_0_3_8_22_40
  next => exact part_0_3_8_22_42
  next => exact part_0_3_8_22_43
  next => exact part_0_3_8_22_45
  next => exact part_0_3_8_22_48
  next => exact part_0_3_8_22_51
  next => exact part_0_3_8_22_53
  next => exact part_0_3_8_22_54
  next => exact part_0_3_8_22_56
  next => exact part_0_3_8_22_57

theorem part_0_3_8_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,8,3,0] [32,37,42,44,45,47,50,52,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_23_32
  next => exact part_0_3_8_23_37
  next => exact part_0_3_8_23_42
  next => exact part_0_3_8_23_44
  next => exact part_0_3_8_23_45
  next => exact part_0_3_8_23_47
  next => exact part_0_3_8_23_50
  next => exact part_0_3_8_23_52
  next => exact part_0_3_8_23_55
  next => exact part_0_3_8_23_56
  next => exact part_0_3_8_23_57

theorem part_0_3_8_25_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,8,3,0] [26,32,40,43,46,48,49,51,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_25_26
  next => exact part_0_3_8_25_32
  next => exact part_0_3_8_25_40
  next => exact part_0_3_8_25_43
  next => exact part_0_3_8_25_46
  next => exact part_0_3_8_25_48
  next => exact part_0_3_8_25_49
  next => exact part_0_3_8_25_51
  next => exact part_0_3_8_25_54
  next => exact part_0_3_8_25_56
  next => exact part_0_3_8_25_57

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_8_25
