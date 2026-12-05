module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_11_14_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,11,2,0] [41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_14_41
  next => exact part_0_2_11_14_43
  next => exact part_0_2_11_14_44
  next => exact part_0_2_11_14_45
  next => exact part_0_2_11_14_46
  next => exact part_0_2_11_14_47
  next => exact part_0_2_11_14_48
  next => exact part_0_2_11_14_49
  next => exact part_0_2_11_14_50
  next => exact part_0_2_11_14_51
  next => exact part_0_2_11_14_52
  next => exact part_0_2_11_14_53
  next => exact part_0_2_11_14_54
  next => exact part_0_2_11_14_55
  next => exact part_0_2_11_14_56
  next => exact part_0_2_11_14_57
  next => exact part_0_2_11_14_58

theorem part_0_2_11_16_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,11,2,0] [40,42,45,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_16_40
  next => exact part_0_2_11_16_42
  next => exact part_0_2_11_16_45
  next => exact part_0_2_11_16_47
  next => exact part_0_2_11_16_49
  next => exact part_0_2_11_16_50
  next => exact part_0_2_11_16_51
  next => exact part_0_2_11_16_52
  next => exact part_0_2_11_16_53
  next => exact part_0_2_11_16_54
  next => exact part_0_2_11_16_55
  next => exact part_0_2_11_16_56
  next => exact part_0_2_11_16_57
  next => exact part_0_2_11_16_58

theorem part_0_2_11_17_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,11,2,0] [27,42,44,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_17_27
  next => exact part_0_2_11_17_42
  next => exact part_0_2_11_17_44
  next => exact part_0_2_11_17_46
  next => exact part_0_2_11_17_48
  next => exact part_0_2_11_17_50
  next => exact part_0_2_11_17_52
  next => exact part_0_2_11_17_53
  next => exact part_0_2_11_17_54
  next => exact part_0_2_11_17_55
  next => exact part_0_2_11_17_56
  next => exact part_0_2_11_17_57
  next => exact part_0_2_11_17_58

theorem part_0_2_11_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,11,2,0] [42,43,48,50,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_19_42
  next => exact part_0_2_11_19_43
  next => exact part_0_2_11_19_48
  next => exact part_0_2_11_19_50
  next => exact part_0_2_11_19_51
  next => exact part_0_2_11_19_52
  next => exact part_0_2_11_19_54
  next => exact part_0_2_11_19_56
  next => exact part_0_2_11_19_58

theorem part_0_2_11_21_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,11,2,0] [27,35,36,37,45,46,47,48,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_21_27
  next => exact part_0_2_11_21_35
  next => exact part_0_2_11_21_36
  next => exact part_0_2_11_21_37
  next => exact part_0_2_11_21_45
  next => exact part_0_2_11_21_46
  next => exact part_0_2_11_21_47
  next => exact part_0_2_11_21_48
  next => exact part_0_2_11_21_54
  next => exact part_0_2_11_21_55
  next => exact part_0_2_11_21_56
  next => exact part_0_2_11_21_57
  next => exact part_0_2_11_21_58

theorem part_0_2_11_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,11,2,0] [28,38,39,40,49,50,51,52,54] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_23_28
  next => exact part_0_2_11_23_38
  next => exact part_0_2_11_23_39
  next => exact part_0_2_11_23_40
  next => exact part_0_2_11_23_49
  next => exact part_0_2_11_23_50
  next => exact part_0_2_11_23_51
  next => exact part_0_2_11_23_52
  next => exact part_0_2_11_23_54

theorem part_0_2_11_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,2,0] [34,36,40,42,45,47,49,51,53,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_26_34
  next => exact part_0_2_11_26_36
  next => exact part_0_2_11_26_40
  next => exact part_0_2_11_26_42
  next => exact part_0_2_11_26_45
  next => exact part_0_2_11_26_47
  next => exact part_0_2_11_26_49
  next => exact part_0_2_11_26_51
  next => exact part_0_2_11_26_53
  next => exact part_0_2_11_26_55
  next => exact part_0_2_11_26_57
  next => exact part_0_2_11_26_58

theorem part_0_2_11_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,11,2,0] [30,37,39,42,44,46,48,51,53,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_27_30
  next => exact part_0_2_11_27_37
  next => exact part_0_2_11_27_39
  next => exact part_0_2_11_27_42
  next => exact part_0_2_11_27_44
  next => exact part_0_2_11_27_46
  next => exact part_0_2_11_27_48
  next => exact part_0_2_11_27_51
  next => exact part_0_2_11_27_53
  next => exact part_0_2_11_27_55
  next => exact part_0_2_11_27_57
  next => exact part_0_2_11_27_58

theorem part_0_2_11_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [11,2,0] [14,16,17,19,21,23,25,26,27,28] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_14
  next => exact part_0_2_11_16
  next => exact part_0_2_11_17
  next => exact part_0_2_11_19
  next => exact part_0_2_11_21
  next => exact part_0_2_11_23
  next => exact part_0_2_11_25
  next => exact part_0_2_11_26
  next => exact part_0_2_11_27
  next => exact part_0_2_11_28

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_11
