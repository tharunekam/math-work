module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_6_14_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,6,1,0] [31,37,38,39,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_14_31
  next => exact part_0_1_6_14_37
  next => exact part_0_1_6_14_38
  next => exact part_0_1_6_14_39
  next => exact part_0_1_6_14_43
  next => exact part_0_1_6_14_44
  next => exact part_0_1_6_14_45
  next => exact part_0_1_6_14_46
  next => exact part_0_1_6_14_47
  next => exact part_0_1_6_14_48
  next => exact part_0_1_6_14_49
  next => exact part_0_1_6_14_50
  next => exact part_0_1_6_14_51
  next => exact part_0_1_6_14_52
  next => exact part_0_1_6_14_53
  next => exact part_0_1_6_14_54
  next => exact part_0_1_6_14_55
  next => exact part_0_1_6_14_56
  next => exact part_0_1_6_14_57
  next => exact part_0_1_6_14_58

theorem part_0_1_6_15_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,6,1,0] [32,37,40,41,42,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_15_32
  next => exact part_0_1_6_15_37
  next => exact part_0_1_6_15_40
  next => exact part_0_1_6_15_41
  next => exact part_0_1_6_15_42
  next => exact part_0_1_6_15_46
  next => exact part_0_1_6_15_47
  next => exact part_0_1_6_15_48
  next => exact part_0_1_6_15_49
  next => exact part_0_1_6_15_50
  next => exact part_0_1_6_15_51
  next => exact part_0_1_6_15_52
  next => exact part_0_1_6_15_53
  next => exact part_0_1_6_15_54
  next => exact part_0_1_6_15_55
  next => exact part_0_1_6_15_56
  next => exact part_0_1_6_15_57
  next => exact part_0_1_6_15_58

theorem part_0_1_6_19_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,6,1,0] [34,35,40,41,46,47,48,49,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_19_34
  next => exact part_0_1_6_19_35
  next => exact part_0_1_6_19_40
  next => exact part_0_1_6_19_41
  next => exact part_0_1_6_19_46
  next => exact part_0_1_6_19_47
  next => exact part_0_1_6_19_48
  next => exact part_0_1_6_19_49
  next => exact part_0_1_6_19_52
  next => exact part_0_1_6_19_53
  next => exact part_0_1_6_19_54
  next => exact part_0_1_6_19_58

theorem part_0_1_6_20_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,6,1,0] [36,37,42,43,47,49,50,51,52,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_20_36
  next => exact part_0_1_6_20_37
  next => exact part_0_1_6_20_42
  next => exact part_0_1_6_20_43
  next => exact part_0_1_6_20_47
  next => exact part_0_1_6_20_49
  next => exact part_0_1_6_20_50
  next => exact part_0_1_6_20_51
  next => exact part_0_1_6_20_52
  next => exact part_0_1_6_20_55
  next => exact part_0_1_6_20_56
  next => exact part_0_1_6_20_57

theorem part_0_1_6_21_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,6,1,0] [29,34,38,39,44,45,49,50,52,53,54,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_21_29
  next => exact part_0_1_6_21_34
  next => exact part_0_1_6_21_38
  next => exact part_0_1_6_21_39
  next => exact part_0_1_6_21_44
  next => exact part_0_1_6_21_45
  next => exact part_0_1_6_21_49
  next => exact part_0_1_6_21_50
  next => exact part_0_1_6_21_52
  next => exact part_0_1_6_21_53
  next => exact part_0_1_6_21_54
  next => exact part_0_1_6_21_55
  next => exact part_0_1_6_21_58

theorem part_0_1_6_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,6,1,0] [31,35,36,40,41,46,47,51,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_22_31
  next => exact part_0_1_6_22_35
  next => exact part_0_1_6_22_36
  next => exact part_0_1_6_22_40
  next => exact part_0_1_6_22_41
  next => exact part_0_1_6_22_46
  next => exact part_0_1_6_22_47
  next => exact part_0_1_6_22_51
  next => exact part_0_1_6_22_52
  next => exact part_0_1_6_22_53
  next => exact part_0_1_6_22_55
  next => exact part_0_1_6_22_56
  next => exact part_0_1_6_22_57
  next => exact part_0_1_6_22_58

theorem part_0_1_6_23_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,6,1,0] [31,32,36,37,38,42,43,48,49,53,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_23_31
  next => exact part_0_1_6_23_32
  next => exact part_0_1_6_23_36
  next => exact part_0_1_6_23_37
  next => exact part_0_1_6_23_38
  next => exact part_0_1_6_23_42
  next => exact part_0_1_6_23_43
  next => exact part_0_1_6_23_48
  next => exact part_0_1_6_23_49
  next => exact part_0_1_6_23_53
  next => exact part_0_1_6_23_54
  next => exact part_0_1_6_23_55
  next => exact part_0_1_6_23_56
  next => exact part_0_1_6_23_58

theorem part_0_1_6_24_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,6,1,0] [32,38,39,40,44,45,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_24_32
  next => exact part_0_1_6_24_38
  next => exact part_0_1_6_24_39
  next => exact part_0_1_6_24_40
  next => exact part_0_1_6_24_44
  next => exact part_0_1_6_24_45
  next => exact part_0_1_6_24_50
  next => exact part_0_1_6_24_51
  next => exact part_0_1_6_24_55
  next => exact part_0_1_6_24_56
  next => exact part_0_1_6_24_57
  next => exact part_0_1_6_24_58

theorem part_0_1_6_25_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,6,1,0] [33,34,40,41,42,46,47,52,53,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_25_33
  next => exact part_0_1_6_25_34
  next => exact part_0_1_6_25_40
  next => exact part_0_1_6_25_41
  next => exact part_0_1_6_25_42
  next => exact part_0_1_6_25_46
  next => exact part_0_1_6_25_47
  next => exact part_0_1_6_25_52
  next => exact part_0_1_6_25_53
  next => exact part_0_1_6_25_57
  next => exact part_0_1_6_25_58

theorem part_0_1_6_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [6,1,0] [14,15,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_14
  next => exact part_0_1_6_15
  next => exact part_0_1_6_19
  next => exact part_0_1_6_20
  next => exact part_0_1_6_21
  next => exact part_0_1_6_22
  next => exact part_0_1_6_23
  next => exact part_0_1_6_24
  next => exact part_0_1_6_25
  next => exact part_0_1_6_26
  next => exact part_0_1_6_27
  next => exact part_0_1_6_28
  next => exact part_0_1_6_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_6
