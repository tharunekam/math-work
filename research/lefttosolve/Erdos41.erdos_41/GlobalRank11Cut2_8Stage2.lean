module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_8Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_8_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,8,2,0] [26,37,39,43,45,48,50,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_19_26
  next => exact part_0_2_8_19_37
  next => exact part_0_2_8_19_39
  next => exact part_0_2_8_19_43
  next => exact part_0_2_8_19_45
  next => exact part_0_2_8_19_48
  next => exact part_0_2_8_19_50
  next => exact part_0_2_8_19_51
  next => exact part_0_2_8_19_52
  next => exact part_0_2_8_19_54
  next => exact part_0_2_8_19_56
  next => exact part_0_2_8_19_58

theorem part_0_2_8_21_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,8,2,0] [30,39,41,43,45,49,51,52,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_21_30
  next => exact part_0_2_8_21_39
  next => exact part_0_2_8_21_41
  next => exact part_0_2_8_21_43
  next => exact part_0_2_8_21_45
  next => exact part_0_2_8_21_49
  next => exact part_0_2_8_21_51
  next => exact part_0_2_8_21_52
  next => exact part_0_2_8_21_54
  next => exact part_0_2_8_21_56
  next => exact part_0_2_8_21_57
  next => exact part_0_2_8_21_58

theorem part_0_2_8_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,8,2,0] [28,34,41,43,45,47,49,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_23_28
  next => exact part_0_2_8_23_34
  next => exact part_0_2_8_23_41
  next => exact part_0_2_8_23_43
  next => exact part_0_2_8_23_45
  next => exact part_0_2_8_23_47
  next => exact part_0_2_8_23_49
  next => exact part_0_2_8_23_51
  next => exact part_0_2_8_23_55
  next => exact part_0_2_8_23_56
  next => exact part_0_2_8_23_57
  next => exact part_0_2_8_23_58

theorem part_0_2_8_25_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,8,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_8_25_47
