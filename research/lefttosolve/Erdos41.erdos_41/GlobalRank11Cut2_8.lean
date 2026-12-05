module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_8_13_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,8,2,0] [33,36,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_13_33
  next => exact part_0_2_8_13_36
  next => exact part_0_2_8_13_38
  next => exact part_0_2_8_13_40
  next => exact part_0_2_8_13_41
  next => exact part_0_2_8_13_42
  next => exact part_0_2_8_13_43
  next => exact part_0_2_8_13_44
  next => exact part_0_2_8_13_45
  next => exact part_0_2_8_13_46
  next => exact part_0_2_8_13_47
  next => exact part_0_2_8_13_48
  next => exact part_0_2_8_13_49
  next => exact part_0_2_8_13_50
  next => exact part_0_2_8_13_51
  next => exact part_0_2_8_13_52
  next => exact part_0_2_8_13_53
  next => exact part_0_2_8_13_54
  next => exact part_0_2_8_13_55
  next => exact part_0_2_8_13_56
  next => exact part_0_2_8_13_57
  next => exact part_0_2_8_13_58

theorem part_0_2_8_15_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,8,2,0] [33,39,40,42,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_15_33
  next => exact part_0_2_8_15_39
  next => exact part_0_2_8_15_40
  next => exact part_0_2_8_15_42
  next => exact part_0_2_8_15_44
  next => exact part_0_2_8_15_46
  next => exact part_0_2_8_15_47
  next => exact part_0_2_8_15_48
  next => exact part_0_2_8_15_49
  next => exact part_0_2_8_15_50
  next => exact part_0_2_8_15_51
  next => exact part_0_2_8_15_52
  next => exact part_0_2_8_15_53
  next => exact part_0_2_8_15_54
  next => exact part_0_2_8_15_55
  next => exact part_0_2_8_15_56
  next => exact part_0_2_8_15_57
  next => exact part_0_2_8_15_58

theorem part_0_2_8_17_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,8,2,0] [37,39,44,45,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_17_37
  next => exact part_0_2_8_17_39
  next => exact part_0_2_8_17_44
  next => exact part_0_2_8_17_45
  next => exact part_0_2_8_17_46
  next => exact part_0_2_8_17_48
  next => exact part_0_2_8_17_50
  next => exact part_0_2_8_17_52
  next => exact part_0_2_8_17_53
  next => exact part_0_2_8_17_54
  next => exact part_0_2_8_17_55
  next => exact part_0_2_8_17_56
  next => exact part_0_2_8_17_57
  next => exact part_0_2_8_17_58

theorem part_0_2_8_19_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,8,2,0]=true := by
  decide +kernel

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

theorem part_0_2_8_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,8,2,0] [30,32,38,43,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_25_30
  next => exact part_0_2_8_25_32
  next => exact part_0_2_8_25_38
  next => exact part_0_2_8_25_43
  next => exact part_0_2_8_25_45
  next => exact part_0_2_8_25_47
  next => exact part_0_2_8_25_49
  next => exact part_0_2_8_25_51
  next => exact part_0_2_8_25_53
  next => exact part_0_2_8_25_55
  next => exact part_0_2_8_25_57

theorem part_0_2_8_26_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,2,0] [31,33,37,41,43,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_26_31
  next => exact part_0_2_8_26_33
  next => exact part_0_2_8_26_37
  next => exact part_0_2_8_26_41
  next => exact part_0_2_8_26_43
  next => exact part_0_2_8_26_45
  next => exact part_0_2_8_26_47
  next => exact part_0_2_8_26_49
  next => exact part_0_2_8_26_51
  next => exact part_0_2_8_26_53
  next => exact part_0_2_8_26_55
  next => exact part_0_2_8_26_57

theorem part_0_2_8_27_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,2,0] [32,34,36,42,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_27_32
  next => exact part_0_2_8_27_34
  next => exact part_0_2_8_27_36
  next => exact part_0_2_8_27_42
  next => exact part_0_2_8_27_45
  next => exact part_0_2_8_27_47
  next => exact part_0_2_8_27_49
  next => exact part_0_2_8_27_51
  next => exact part_0_2_8_27_53
  next => exact part_0_2_8_27_55
  next => exact part_0_2_8_27_57

theorem part_0_2_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,2,0] [13,15,17,19,21,23,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_13
  next => exact part_0_2_8_15
  next => exact part_0_2_8_17
  next => exact part_0_2_8_19
  next => exact part_0_2_8_21
  next => exact part_0_2_8_23
  next => exact part_0_2_8_25
  next => exact part_0_2_8_26
  next => exact part_0_2_8_27
  next => exact part_0_2_8_28
  next => exact part_0_2_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_8
