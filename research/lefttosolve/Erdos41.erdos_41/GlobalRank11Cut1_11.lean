module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_11_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,11,1,0] [43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_14_43
  next => exact part_0_1_11_14_44
  next => exact part_0_1_11_14_45
  next => exact part_0_1_11_14_46
  next => exact part_0_1_11_14_47
  next => exact part_0_1_11_14_48
  next => exact part_0_1_11_14_49
  next => exact part_0_1_11_14_50
  next => exact part_0_1_11_14_51
  next => exact part_0_1_11_14_52
  next => exact part_0_1_11_14_53
  next => exact part_0_1_11_14_54
  next => exact part_0_1_11_14_55
  next => exact part_0_1_11_14_56
  next => exact part_0_1_11_14_57
  next => exact part_0_1_11_14_58

theorem part_0_1_11_15_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,11,1,0] [38,42,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_15_38
  next => exact part_0_1_11_15_42
  next => exact part_0_1_11_15_46
  next => exact part_0_1_11_15_47
  next => exact part_0_1_11_15_48
  next => exact part_0_1_11_15_49
  next => exact part_0_1_11_15_50
  next => exact part_0_1_11_15_51
  next => exact part_0_1_11_15_52
  next => exact part_0_1_11_15_53
  next => exact part_0_1_11_15_54
  next => exact part_0_1_11_15_55
  next => exact part_0_1_11_15_56
  next => exact part_0_1_11_15_57
  next => exact part_0_1_11_15_58

theorem part_0_1_11_17_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,11,1,0] [30,36,41,42,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_17_30
  next => exact part_0_1_11_17_36
  next => exact part_0_1_11_17_41
  next => exact part_0_1_11_17_42
  next => exact part_0_1_11_17_46
  next => exact part_0_1_11_17_47
  next => exact part_0_1_11_17_48
  next => exact part_0_1_11_17_52
  next => exact part_0_1_11_17_53
  next => exact part_0_1_11_17_54
  next => exact part_0_1_11_17_55
  next => exact part_0_1_11_17_56
  next => exact part_0_1_11_17_57
  next => exact part_0_1_11_17_58

theorem part_0_1_11_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,11,1,0] [41,44,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_18_41
  next => exact part_0_1_11_18_44
  next => exact part_0_1_11_18_48
  next => exact part_0_1_11_18_49
  next => exact part_0_1_11_18_50
  next => exact part_0_1_11_18_51
  next => exact part_0_1_11_18_55
  next => exact part_0_1_11_18_56
  next => exact part_0_1_11_18_57
  next => exact part_0_1_11_18_58

theorem part_0_1_11_19_25_65 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [65,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_66 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [66,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_70 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [70,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_71 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [71,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_72 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [72,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_76 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [76,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_77 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [77,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_78 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [78,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_79 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [79,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_80 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [80,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_81 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [81,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_82 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [82,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_83 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [83,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_84 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [84,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_85 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [85,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_86 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [86,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_87 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [87,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_88 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [88,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_89 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [89,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_90 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [90,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_91 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [91,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_92 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [92,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_93 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [93,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_94 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [94,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_95 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [95,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_96 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [96,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_97 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [97,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_98 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [98,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_99 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [99,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_100 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [100,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [25,19,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 5 5 [25,19,11,1,0] [65,66,70,71,72,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_19_25_65
  next => exact part_0_1_11_19_25_66
  next => exact part_0_1_11_19_25_70
  next => exact part_0_1_11_19_25_71
  next => exact part_0_1_11_19_25_72
  next => exact part_0_1_11_19_25_76
  next => exact part_0_1_11_19_25_77
  next => exact part_0_1_11_19_25_78
  next => exact part_0_1_11_19_25_79
  next => exact part_0_1_11_19_25_80
  next => exact part_0_1_11_19_25_81
  next => exact part_0_1_11_19_25_82
  next => exact part_0_1_11_19_25_83
  next => exact part_0_1_11_19_25_84
  next => exact part_0_1_11_19_25_85
  next => exact part_0_1_11_19_25_86
  next => exact part_0_1_11_19_25_87
  next => exact part_0_1_11_19_25_88
  next => exact part_0_1_11_19_25_89
  next => exact part_0_1_11_19_25_90
  next => exact part_0_1_11_19_25_91
  next => exact part_0_1_11_19_25_92
  next => exact part_0_1_11_19_25_93
  next => exact part_0_1_11_19_25_94
  next => exact part_0_1_11_19_25_95
  next => exact part_0_1_11_19_25_96
  next => exact part_0_1_11_19_25_97
  next => exact part_0_1_11_19_25_98
  next => exact part_0_1_11_19_25_99
  next => exact part_0_1_11_19_25_100

theorem part_0_1_11_19_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,11,1,0] [25,34,42,43,44,50,51,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_19_25
  next => exact part_0_1_11_19_34
  next => exact part_0_1_11_19_42
  next => exact part_0_1_11_19_43
  next => exact part_0_1_11_19_44
  next => exact part_0_1_11_19_50
  next => exact part_0_1_11_19_51
  next => exact part_0_1_11_19_52
  next => exact part_0_1_11_19_53
  next => exact part_0_1_11_19_54
  next => exact part_0_1_11_19_58

theorem part_0_1_11_24_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,11,1,0] [28,30,39,40,41,42,43,51,52,53,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_24_28
  next => exact part_0_1_11_24_30
  next => exact part_0_1_11_24_39
  next => exact part_0_1_11_24_40
  next => exact part_0_1_11_24_41
  next => exact part_0_1_11_24_42
  next => exact part_0_1_11_24_43
  next => exact part_0_1_11_24_51
  next => exact part_0_1_11_24_52
  next => exact part_0_1_11_24_53
  next => exact part_0_1_11_24_54
  next => exact part_0_1_11_24_55
  next => exact part_0_1_11_24_56

theorem part_0_1_11_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,1,0] [29,34,43,44,45,49,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_26_29
  next => exact part_0_1_11_26_34
  next => exact part_0_1_11_26_43
  next => exact part_0_1_11_26_44
  next => exact part_0_1_11_26_45
  next => exact part_0_1_11_26_49
  next => exact part_0_1_11_26_54
  next => exact part_0_1_11_26_55
  next => exact part_0_1_11_26_57
  next => exact part_0_1_11_26_58

theorem part_0_1_11_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,11,1,0] [30,34,41,45,46,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_27_30
  next => exact part_0_1_11_27_34
  next => exact part_0_1_11_27_41
  next => exact part_0_1_11_27_45
  next => exact part_0_1_11_27_46
  next => exact part_0_1_11_27_50
  next => exact part_0_1_11_27_51
  next => exact part_0_1_11_27_56
  next => exact part_0_1_11_27_57
  next => exact part_0_1_11_27_58

theorem part_0_1_11_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [11,1,0] [14,15,17,18,19,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_14
  next => exact part_0_1_11_15
  next => exact part_0_1_11_17
  next => exact part_0_1_11_18
  next => exact part_0_1_11_19
  next => exact part_0_1_11_24
  next => exact part_0_1_11_25
  next => exact part_0_1_11_26
  next => exact part_0_1_11_27
  next => exact part_0_1_11_28
  next => exact part_0_1_11_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11
