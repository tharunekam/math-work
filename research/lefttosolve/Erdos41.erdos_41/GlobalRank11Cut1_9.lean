module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_9_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,9,1,0] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_12_37
  next => exact part_0_1_9_12_38
  next => exact part_0_1_9_12_39
  next => exact part_0_1_9_12_40
  next => exact part_0_1_9_12_41
  next => exact part_0_1_9_12_42
  next => exact part_0_1_9_12_43
  next => exact part_0_1_9_12_44
  next => exact part_0_1_9_12_45
  next => exact part_0_1_9_12_46
  next => exact part_0_1_9_12_47
  next => exact part_0_1_9_12_48
  next => exact part_0_1_9_12_49
  next => exact part_0_1_9_12_50
  next => exact part_0_1_9_12_51
  next => exact part_0_1_9_12_52
  next => exact part_0_1_9_12_53
  next => exact part_0_1_9_12_54
  next => exact part_0_1_9_12_55
  next => exact part_0_1_9_12_56
  next => exact part_0_1_9_12_57
  next => exact part_0_1_9_12_58

theorem part_0_1_9_14_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,9,1,0] [34,38,39,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_14_34
  next => exact part_0_1_9_14_38
  next => exact part_0_1_9_14_39
  next => exact part_0_1_9_14_43
  next => exact part_0_1_9_14_44
  next => exact part_0_1_9_14_45
  next => exact part_0_1_9_14_46
  next => exact part_0_1_9_14_47
  next => exact part_0_1_9_14_48
  next => exact part_0_1_9_14_49
  next => exact part_0_1_9_14_50
  next => exact part_0_1_9_14_51
  next => exact part_0_1_9_14_52
  next => exact part_0_1_9_14_53
  next => exact part_0_1_9_14_54
  next => exact part_0_1_9_14_55
  next => exact part_0_1_9_14_56
  next => exact part_0_1_9_14_57
  next => exact part_0_1_9_14_58

theorem part_0_1_9_15_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,9,1,0] [34,40,41,42,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_15_34
  next => exact part_0_1_9_15_40
  next => exact part_0_1_9_15_41
  next => exact part_0_1_9_15_42
  next => exact part_0_1_9_15_46
  next => exact part_0_1_9_15_47
  next => exact part_0_1_9_15_48
  next => exact part_0_1_9_15_49
  next => exact part_0_1_9_15_50
  next => exact part_0_1_9_15_51
  next => exact part_0_1_9_15_52
  next => exact part_0_1_9_15_53
  next => exact part_0_1_9_15_54
  next => exact part_0_1_9_15_55
  next => exact part_0_1_9_15_56
  next => exact part_0_1_9_15_57
  next => exact part_0_1_9_15_58

theorem part_0_1_9_20_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,9,1,0] [33,34,35,43,44,45,46,52,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_20_33
  next => exact part_0_1_9_20_34
  next => exact part_0_1_9_20_35
  next => exact part_0_1_9_20_43
  next => exact part_0_1_9_20_44
  next => exact part_0_1_9_20_45
  next => exact part_0_1_9_20_46
  next => exact part_0_1_9_20_52
  next => exact part_0_1_9_20_53
  next => exact part_0_1_9_20_54
  next => exact part_0_1_9_20_55
  next => exact part_0_1_9_20_56
  next => exact part_0_1_9_20_57

theorem part_0_1_9_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,9,1,0] [35,36,44,46,47,48,52,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_21_35
  next => exact part_0_1_9_21_36
  next => exact part_0_1_9_21_44
  next => exact part_0_1_9_21_46
  next => exact part_0_1_9_21_47
  next => exact part_0_1_9_21_48
  next => exact part_0_1_9_21_52
  next => exact part_0_1_9_21_55
  next => exact part_0_1_9_21_56
  next => exact part_0_1_9_21_57
  next => exact part_0_1_9_21_58

theorem part_0_1_9_22_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,9,1,0]=true := by
  decide +kernel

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
