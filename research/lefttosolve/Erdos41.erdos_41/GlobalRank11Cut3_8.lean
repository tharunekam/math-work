module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_8_15_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,8,3,0] [36,40,41,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_15_36
  next => exact part_0_3_8_15_40
  next => exact part_0_3_8_15_41
  next => exact part_0_3_8_15_43
  next => exact part_0_3_8_15_44
  next => exact part_0_3_8_15_46
  next => exact part_0_3_8_15_47
  next => exact part_0_3_8_15_48
  next => exact part_0_3_8_15_49
  next => exact part_0_3_8_15_50
  next => exact part_0_3_8_15_51
  next => exact part_0_3_8_15_52
  next => exact part_0_3_8_15_53
  next => exact part_0_3_8_15_54
  next => exact part_0_3_8_15_55
  next => exact part_0_3_8_15_56
  next => exact part_0_3_8_15_57
  next => exact part_0_3_8_15_58

theorem part_0_3_8_17_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,8,3,0] [32,38,41,44,46,47,49,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_17_32
  next => exact part_0_3_8_17_38
  next => exact part_0_3_8_17_41
  next => exact part_0_3_8_17_44
  next => exact part_0_3_8_17_46
  next => exact part_0_3_8_17_47
  next => exact part_0_3_8_17_49
  next => exact part_0_3_8_17_50
  next => exact part_0_3_8_17_52
  next => exact part_0_3_8_17_53
  next => exact part_0_3_8_17_54
  next => exact part_0_3_8_17_55
  next => exact part_0_3_8_17_56
  next => exact part_0_3_8_17_57
  next => exact part_0_3_8_17_58

theorem part_0_3_8_20_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,8,3,0] [38,39,41,46,47,50,51,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_20_38
  next => exact part_0_3_8_20_39
  next => exact part_0_3_8_20_41
  next => exact part_0_3_8_20_46
  next => exact part_0_3_8_20_47
  next => exact part_0_3_8_20_50
  next => exact part_0_3_8_20_51
  next => exact part_0_3_8_20_53
  next => exact part_0_3_8_20_55
  next => exact part_0_3_8_20_56
  next => exact part_0_3_8_20_58

theorem part_0_3_8_22_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [23,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,8,3,0]=true := by
  decide +kernel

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

theorem part_0_3_8_26_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,3,0] [27,33,38,40,43,45,48,50,51,53,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_26_27
  next => exact part_0_3_8_26_33
  next => exact part_0_3_8_26_38
  next => exact part_0_3_8_26_40
  next => exact part_0_3_8_26_43
  next => exact part_0_3_8_26_45
  next => exact part_0_3_8_26_48
  next => exact part_0_3_8_26_50
  next => exact part_0_3_8_26_51
  next => exact part_0_3_8_26_53
  next => exact part_0_3_8_26_56
  next => exact part_0_3_8_26_58

theorem part_0_3_8_27_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,3,0] [28,34,36,42,44,45,47,50,52,53,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_27_28
  next => exact part_0_3_8_27_34
  next => exact part_0_3_8_27_36
  next => exact part_0_3_8_27_42
  next => exact part_0_3_8_27_44
  next => exact part_0_3_8_27_45
  next => exact part_0_3_8_27_47
  next => exact part_0_3_8_27_50
  next => exact part_0_3_8_27_52
  next => exact part_0_3_8_27_53
  next => exact part_0_3_8_27_55
  next => exact part_0_3_8_27_58

theorem part_0_3_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,3,0] [15,17,20,22,23,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_15
  next => exact part_0_3_8_17
  next => exact part_0_3_8_20
  next => exact part_0_3_8_22
  next => exact part_0_3_8_23
  next => exact part_0_3_8_25
  next => exact part_0_3_8_26
  next => exact part_0_3_8_27
  next => exact part_0_3_8_28
  next => exact part_0_3_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_8
