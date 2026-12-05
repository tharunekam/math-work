module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_7_13_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,7,2,0] [34,36,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_13_34
  next => exact part_0_2_7_13_36
  next => exact part_0_2_7_13_38
  next => exact part_0_2_7_13_40
  next => exact part_0_2_7_13_41
  next => exact part_0_2_7_13_42
  next => exact part_0_2_7_13_43
  next => exact part_0_2_7_13_44
  next => exact part_0_2_7_13_45
  next => exact part_0_2_7_13_46
  next => exact part_0_2_7_13_47
  next => exact part_0_2_7_13_48
  next => exact part_0_2_7_13_49
  next => exact part_0_2_7_13_50
  next => exact part_0_2_7_13_51
  next => exact part_0_2_7_13_52
  next => exact part_0_2_7_13_53
  next => exact part_0_2_7_13_54
  next => exact part_0_2_7_13_55
  next => exact part_0_2_7_13_56
  next => exact part_0_2_7_13_57
  next => exact part_0_2_7_13_58

theorem part_0_2_7_15_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,7,2,0] [34,39,40,42,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_15_34
  next => exact part_0_2_7_15_39
  next => exact part_0_2_7_15_40
  next => exact part_0_2_7_15_42
  next => exact part_0_2_7_15_44
  next => exact part_0_2_7_15_46
  next => exact part_0_2_7_15_47
  next => exact part_0_2_7_15_48
  next => exact part_0_2_7_15_49
  next => exact part_0_2_7_15_50
  next => exact part_0_2_7_15_51
  next => exact part_0_2_7_15_52
  next => exact part_0_2_7_15_53
  next => exact part_0_2_7_15_54
  next => exact part_0_2_7_15_55
  next => exact part_0_2_7_15_56
  next => exact part_0_2_7_15_57
  next => exact part_0_2_7_15_58

theorem part_0_2_7_18_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,7,2,0] [33,35,37,42,44,46,48,49,51,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_18_33
  next => exact part_0_2_7_18_35
  next => exact part_0_2_7_18_37
  next => exact part_0_2_7_18_42
  next => exact part_0_2_7_18_44
  next => exact part_0_2_7_18_46
  next => exact part_0_2_7_18_48
  next => exact part_0_2_7_18_49
  next => exact part_0_2_7_18_51
  next => exact part_0_2_7_18_53
  next => exact part_0_2_7_18_55
  next => exact part_0_2_7_18_56
  next => exact part_0_2_7_18_57
  next => exact part_0_2_7_18_58

theorem part_0_2_7_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,7,2,0] [37,39,41,44,48,49,50,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_20_37
  next => exact part_0_2_7_20_39
  next => exact part_0_2_7_20_41
  next => exact part_0_2_7_20_44
  next => exact part_0_2_7_20_48
  next => exact part_0_2_7_20_49
  next => exact part_0_2_7_20_50
  next => exact part_0_2_7_20_52
  next => exact part_0_2_7_20_54
  next => exact part_0_2_7_20_55
  next => exact part_0_2_7_20_57

theorem part_0_2_7_22_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,2,0] [28,38,41,43,45,48,50,53,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_22_28
  next => exact part_0_2_7_22_38
  next => exact part_0_2_7_22_41
  next => exact part_0_2_7_22_43
  next => exact part_0_2_7_22_45
  next => exact part_0_2_7_22_48
  next => exact part_0_2_7_22_50
  next => exact part_0_2_7_22_53
  next => exact part_0_2_7_22_54
  next => exact part_0_2_7_22_55
  next => exact part_0_2_7_22_56
  next => exact part_0_2_7_22_58

theorem part_0_2_7_23_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,2,0] [29,36,38,40,43,45,47,50,52,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_23_29
  next => exact part_0_2_7_23_36
  next => exact part_0_2_7_23_38
  next => exact part_0_2_7_23_40
  next => exact part_0_2_7_23_43
  next => exact part_0_2_7_23_45
  next => exact part_0_2_7_23_47
  next => exact part_0_2_7_23_50
  next => exact part_0_2_7_23_52
  next => exact part_0_2_7_23_54
  next => exact part_0_2_7_23_56
  next => exact part_0_2_7_23_57
  next => exact part_0_2_7_23_58

theorem part_0_2_7_24_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,2,0] [30,32,37,40,42,45,47,49,52,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_24_30
  next => exact part_0_2_7_24_32
  next => exact part_0_2_7_24_37
  next => exact part_0_2_7_24_40
  next => exact part_0_2_7_24_42
  next => exact part_0_2_7_24_45
  next => exact part_0_2_7_24_47
  next => exact part_0_2_7_24_49
  next => exact part_0_2_7_24_52
  next => exact part_0_2_7_24_54
  next => exact part_0_2_7_24_56
  next => exact part_0_2_7_24_57

theorem part_0_2_7_25_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,2,0] [31,33,40,42,44,47,49,51,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_25_31
  next => exact part_0_2_7_25_33
  next => exact part_0_2_7_25_40
  next => exact part_0_2_7_25_42
  next => exact part_0_2_7_25_44
  next => exact part_0_2_7_25_47
  next => exact part_0_2_7_25_49
  next => exact part_0_2_7_25_51
  next => exact part_0_2_7_25_54
  next => exact part_0_2_7_25_56
  next => exact part_0_2_7_25_58

theorem part_0_2_7_26_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,7,2,0] [32,34,37,41,42,44,46,49,51,53,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_26_32
  next => exact part_0_2_7_26_34
  next => exact part_0_2_7_26_37
  next => exact part_0_2_7_26_41
  next => exact part_0_2_7_26_42
  next => exact part_0_2_7_26_44
  next => exact part_0_2_7_26_46
  next => exact part_0_2_7_26_49
  next => exact part_0_2_7_26_51
  next => exact part_0_2_7_26_53
  next => exact part_0_2_7_26_56
  next => exact part_0_2_7_26_58

theorem part_0_2_7_27_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,7,2,0] [33,35,38,43,44,46,48,51,53,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_27_33
  next => exact part_0_2_7_27_35
  next => exact part_0_2_7_27_38
  next => exact part_0_2_7_27_43
  next => exact part_0_2_7_27_44
  next => exact part_0_2_7_27_46
  next => exact part_0_2_7_27_48
  next => exact part_0_2_7_27_51
  next => exact part_0_2_7_27_53
  next => exact part_0_2_7_27_55
  next => exact part_0_2_7_27_58

theorem part_0_2_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,2,0] [13,15,18,20,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_13
  next => exact part_0_2_7_15
  next => exact part_0_2_7_18
  next => exact part_0_2_7_20
  next => exact part_0_2_7_22
  next => exact part_0_2_7_23
  next => exact part_0_2_7_24
  next => exact part_0_2_7_25
  next => exact part_0_2_7_26
  next => exact part_0_2_7_27
  next => exact part_0_2_7_28
  next => exact part_0_2_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_7
