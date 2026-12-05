module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_10_13_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,10,2,0] [38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_13_38
  next => exact part_0_2_10_13_40
  next => exact part_0_2_10_13_41
  next => exact part_0_2_10_13_42
  next => exact part_0_2_10_13_43
  next => exact part_0_2_10_13_44
  next => exact part_0_2_10_13_45
  next => exact part_0_2_10_13_46
  next => exact part_0_2_10_13_47
  next => exact part_0_2_10_13_48
  next => exact part_0_2_10_13_49
  next => exact part_0_2_10_13_50
  next => exact part_0_2_10_13_51
  next => exact part_0_2_10_13_52
  next => exact part_0_2_10_13_53
  next => exact part_0_2_10_13_54
  next => exact part_0_2_10_13_55
  next => exact part_0_2_10_13_56
  next => exact part_0_2_10_13_57
  next => exact part_0_2_10_13_58

theorem part_0_2_10_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,10,2,0] [38,43,45,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_17_38
  next => exact part_0_2_10_17_43
  next => exact part_0_2_10_17_45
  next => exact part_0_2_10_17_46
  next => exact part_0_2_10_17_48
  next => exact part_0_2_10_17_50
  next => exact part_0_2_10_17_52
  next => exact part_0_2_10_17_53
  next => exact part_0_2_10_17_54
  next => exact part_0_2_10_17_55
  next => exact part_0_2_10_17_56
  next => exact part_0_2_10_17_57
  next => exact part_0_2_10_17_58

theorem part_0_2_10_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,10,2,0] [32,33,41,42,43,49,50,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_19_32
  next => exact part_0_2_10_19_33
  next => exact part_0_2_10_19_41
  next => exact part_0_2_10_19_42
  next => exact part_0_2_10_19_43
  next => exact part_0_2_10_19_49
  next => exact part_0_2_10_19_50
  next => exact part_0_2_10_19_51
  next => exact part_0_2_10_19_52
  next => exact part_0_2_10_19_54
  next => exact part_0_2_10_19_56
  next => exact part_0_2_10_19_58

theorem part_0_2_10_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,10,2,0] [35,36,45,46,47,49,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_21_35
  next => exact part_0_2_10_21_36
  next => exact part_0_2_10_21_45
  next => exact part_0_2_10_21_46
  next => exact part_0_2_10_21_47
  next => exact part_0_2_10_21_49
  next => exact part_0_2_10_21_54
  next => exact part_0_2_10_21_55
  next => exact part_0_2_10_21_56
  next => exact part_0_2_10_21_57
  next => exact part_0_2_10_21_58

theorem part_0_2_10_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,10,2,0] [32,37,40,45,47,50,51,53,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_23_32
  next => exact part_0_2_10_23_37
  next => exact part_0_2_10_23_40
  next => exact part_0_2_10_23_45
  next => exact part_0_2_10_23_47
  next => exact part_0_2_10_23_50
  next => exact part_0_2_10_23_51
  next => exact part_0_2_10_23_53
  next => exact part_0_2_10_23_55
  next => exact part_0_2_10_23_58

theorem part_0_2_10_24_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,10,2,0] [27,33,37,39,41,43,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_24_27
  next => exact part_0_2_10_24_33
  next => exact part_0_2_10_24_37
  next => exact part_0_2_10_24_39
  next => exact part_0_2_10_24_41
  next => exact part_0_2_10_24_43
  next => exact part_0_2_10_24_45
  next => exact part_0_2_10_24_47
  next => exact part_0_2_10_24_49
  next => exact part_0_2_10_24_51
  next => exact part_0_2_10_24_53
  next => exact part_0_2_10_24_55
  next => exact part_0_2_10_24_57

theorem part_0_2_10_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,10,2,0] [34,36,39,44,47,49,51,53,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_25_34
  next => exact part_0_2_10_25_36
  next => exact part_0_2_10_25_39
  next => exact part_0_2_10_25_44
  next => exact part_0_2_10_25_47
  next => exact part_0_2_10_25_49
  next => exact part_0_2_10_25_51
  next => exact part_0_2_10_25_53
  next => exact part_0_2_10_25_54
  next => exact part_0_2_10_25_57

theorem part_0_2_10_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,10,2,0]=true := by
  decide +kernel

theorem part_0_2_10 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [10,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [10,2,0] [13,17,19,21,23,24,25,27,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_10_13
  next => exact part_0_2_10_17
  next => exact part_0_2_10_19
  next => exact part_0_2_10_21
  next => exact part_0_2_10_23
  next => exact part_0_2_10_24
  next => exact part_0_2_10_25
  next => exact part_0_2_10_27
  next => exact part_0_2_10_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_10
