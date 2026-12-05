module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_4_13_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,4,1,0] [32,33,36,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_13_32
  next => exact part_0_1_4_13_33
  next => exact part_0_1_4_13_36
  next => exact part_0_1_4_13_40
  next => exact part_0_1_4_13_41
  next => exact part_0_1_4_13_42
  next => exact part_0_1_4_13_43
  next => exact part_0_1_4_13_44
  next => exact part_0_1_4_13_45
  next => exact part_0_1_4_13_46
  next => exact part_0_1_4_13_47
  next => exact part_0_1_4_13_48
  next => exact part_0_1_4_13_49
  next => exact part_0_1_4_13_50
  next => exact part_0_1_4_13_51
  next => exact part_0_1_4_13_52
  next => exact part_0_1_4_13_53
  next => exact part_0_1_4_13_54
  next => exact part_0_1_4_13_55
  next => exact part_0_1_4_13_56
  next => exact part_0_1_4_13_57
  next => exact part_0_1_4_13_58

theorem part_0_1_4_14_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,4,1,0] [33,35,36,39,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_14_33
  next => exact part_0_1_4_14_35
  next => exact part_0_1_4_14_36
  next => exact part_0_1_4_14_39
  next => exact part_0_1_4_14_43
  next => exact part_0_1_4_14_44
  next => exact part_0_1_4_14_45
  next => exact part_0_1_4_14_46
  next => exact part_0_1_4_14_47
  next => exact part_0_1_4_14_48
  next => exact part_0_1_4_14_49
  next => exact part_0_1_4_14_50
  next => exact part_0_1_4_14_51
  next => exact part_0_1_4_14_52
  next => exact part_0_1_4_14_53
  next => exact part_0_1_4_14_54
  next => exact part_0_1_4_14_55
  next => exact part_0_1_4_14_56
  next => exact part_0_1_4_14_57
  next => exact part_0_1_4_14_58

theorem part_0_1_4_15_24_60 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [60,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_65 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [65,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_66 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [66,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_69 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [69,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_73 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [73,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_74 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [74,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_75 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [75,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_76 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [76,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_77 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [77,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_78 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [78,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_79 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [79,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_80 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [80,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_81 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [81,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_82 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [82,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_83 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [83,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_84 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [84,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_85 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [85,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_86 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [86,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_87 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [87,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_88 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [88,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_89 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [89,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_90 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [90,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_91 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [91,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_92 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [92,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_93 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [93,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_94 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [94,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_95 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [95,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_96 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [96,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_97 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [97,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_98 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [98,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_99 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [99,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24_100 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [100,24,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [24,15,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 5 5 [24,15,4,1,0] [60,65,66,69,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_15_24_60
  next => exact part_0_1_4_15_24_65
  next => exact part_0_1_4_15_24_66
  next => exact part_0_1_4_15_24_69
  next => exact part_0_1_4_15_24_73
  next => exact part_0_1_4_15_24_74
  next => exact part_0_1_4_15_24_75
  next => exact part_0_1_4_15_24_76
  next => exact part_0_1_4_15_24_77
  next => exact part_0_1_4_15_24_78
  next => exact part_0_1_4_15_24_79
  next => exact part_0_1_4_15_24_80
  next => exact part_0_1_4_15_24_81
  next => exact part_0_1_4_15_24_82
  next => exact part_0_1_4_15_24_83
  next => exact part_0_1_4_15_24_84
  next => exact part_0_1_4_15_24_85
  next => exact part_0_1_4_15_24_86
  next => exact part_0_1_4_15_24_87
  next => exact part_0_1_4_15_24_88
  next => exact part_0_1_4_15_24_89
  next => exact part_0_1_4_15_24_90
  next => exact part_0_1_4_15_24_91
  next => exact part_0_1_4_15_24_92
  next => exact part_0_1_4_15_24_93
  next => exact part_0_1_4_15_24_94
  next => exact part_0_1_4_15_24_95
  next => exact part_0_1_4_15_24_96
  next => exact part_0_1_4_15_24_97
  next => exact part_0_1_4_15_24_98
  next => exact part_0_1_4_15_24_99
  next => exact part_0_1_4_15_24_100

theorem part_0_1_4_15_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,4,1,0] [24,35,36,38,39,42,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_15_24
  next => exact part_0_1_4_15_35
  next => exact part_0_1_4_15_36
  next => exact part_0_1_4_15_38
  next => exact part_0_1_4_15_39
  next => exact part_0_1_4_15_42
  next => exact part_0_1_4_15_46
  next => exact part_0_1_4_15_47
  next => exact part_0_1_4_15_48
  next => exact part_0_1_4_15_49
  next => exact part_0_1_4_15_50
  next => exact part_0_1_4_15_51
  next => exact part_0_1_4_15_52
  next => exact part_0_1_4_15_53
  next => exact part_0_1_4_15_54
  next => exact part_0_1_4_15_55
  next => exact part_0_1_4_15_56
  next => exact part_0_1_4_15_57
  next => exact part_0_1_4_15_58

theorem part_0_1_4_16_26_59 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [59,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_65 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [65,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_69 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [69,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_71 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [71,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_72 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [72,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_75 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [75,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_79 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [79,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_80 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [80,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_81 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [81,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_82 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [82,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_83 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [83,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_84 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [84,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_85 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [85,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_86 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [86,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_87 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [87,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_88 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [88,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_89 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [89,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_90 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [90,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_91 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [91,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_92 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [92,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_93 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [93,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_94 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [94,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_95 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [95,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_96 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [96,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_97 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [97,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_98 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [98,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_99 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [99,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26_100 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [100,26,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,16,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 5 5 [26,16,4,1,0] [59,65,69,71,72,75,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_16_26_59
  next => exact part_0_1_4_16_26_65
  next => exact part_0_1_4_16_26_69
  next => exact part_0_1_4_16_26_71
  next => exact part_0_1_4_16_26_72
  next => exact part_0_1_4_16_26_75
  next => exact part_0_1_4_16_26_79
  next => exact part_0_1_4_16_26_80
  next => exact part_0_1_4_16_26_81
  next => exact part_0_1_4_16_26_82
  next => exact part_0_1_4_16_26_83
  next => exact part_0_1_4_16_26_84
  next => exact part_0_1_4_16_26_85
  next => exact part_0_1_4_16_26_86
  next => exact part_0_1_4_16_26_87
  next => exact part_0_1_4_16_26_88
  next => exact part_0_1_4_16_26_89
  next => exact part_0_1_4_16_26_90
  next => exact part_0_1_4_16_26_91
  next => exact part_0_1_4_16_26_92
  next => exact part_0_1_4_16_26_93
  next => exact part_0_1_4_16_26_94
  next => exact part_0_1_4_16_26_95
  next => exact part_0_1_4_16_26_96
  next => exact part_0_1_4_16_26_97
  next => exact part_0_1_4_16_26_98
  next => exact part_0_1_4_16_26_99
  next => exact part_0_1_4_16_26_100

theorem part_0_1_4_16_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,4,1,0] [26,37,38,39,41,42,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_16_26
  next => exact part_0_1_4_16_37
  next => exact part_0_1_4_16_38
  next => exact part_0_1_4_16_39
  next => exact part_0_1_4_16_41
  next => exact part_0_1_4_16_42
  next => exact part_0_1_4_16_45
  next => exact part_0_1_4_16_49
  next => exact part_0_1_4_16_50
  next => exact part_0_1_4_16_51
  next => exact part_0_1_4_16_52
  next => exact part_0_1_4_16_53
  next => exact part_0_1_4_16_54
  next => exact part_0_1_4_16_55
  next => exact part_0_1_4_16_56
  next => exact part_0_1_4_16_57
  next => exact part_0_1_4_16_58

theorem part_0_1_4_17_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,4,1,0] [28,39,40,41,42,44,45,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_17_28
  next => exact part_0_1_4_17_39
  next => exact part_0_1_4_17_40
  next => exact part_0_1_4_17_41
  next => exact part_0_1_4_17_42
  next => exact part_0_1_4_17_44
  next => exact part_0_1_4_17_45
  next => exact part_0_1_4_17_48
  next => exact part_0_1_4_17_52
  next => exact part_0_1_4_17_53
  next => exact part_0_1_4_17_54
  next => exact part_0_1_4_17_55
  next => exact part_0_1_4_17_56
  next => exact part_0_1_4_17_57
  next => exact part_0_1_4_17_58

theorem part_0_1_4_18_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,4,1,0] [30,41,42,43,44,45,47,48,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_18_30
  next => exact part_0_1_4_18_41
  next => exact part_0_1_4_18_42
  next => exact part_0_1_4_18_43
  next => exact part_0_1_4_18_44
  next => exact part_0_1_4_18_45
  next => exact part_0_1_4_18_47
  next => exact part_0_1_4_18_48
  next => exact part_0_1_4_18_51
  next => exact part_0_1_4_18_55
  next => exact part_0_1_4_18_56
  next => exact part_0_1_4_18_57
  next => exact part_0_1_4_18_58

theorem part_0_1_4_19_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,4,1,0] [29,32,43,44,45,46,47,48,50,51,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_19_29
  next => exact part_0_1_4_19_32
  next => exact part_0_1_4_19_43
  next => exact part_0_1_4_19_44
  next => exact part_0_1_4_19_45
  next => exact part_0_1_4_19_46
  next => exact part_0_1_4_19_47
  next => exact part_0_1_4_19_48
  next => exact part_0_1_4_19_50
  next => exact part_0_1_4_19_51
  next => exact part_0_1_4_19_54
  next => exact part_0_1_4_19_58

theorem part_0_1_4_20_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,4,1,0] [29,31,34,45,46,47,48,49,50,51,53,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_20_29
  next => exact part_0_1_4_20_31
  next => exact part_0_1_4_20_34
  next => exact part_0_1_4_20_45
  next => exact part_0_1_4_20_46
  next => exact part_0_1_4_20_47
  next => exact part_0_1_4_20_48
  next => exact part_0_1_4_20_49
  next => exact part_0_1_4_20_50
  next => exact part_0_1_4_20_51
  next => exact part_0_1_4_20_53
  next => exact part_0_1_4_20_54
  next => exact part_0_1_4_20_57

theorem part_0_1_4_21_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,4,1,0] [30,32,33,36,47,48,49,50,51,52,53,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_21_30
  next => exact part_0_1_4_21_32
  next => exact part_0_1_4_21_33
  next => exact part_0_1_4_21_36
  next => exact part_0_1_4_21_47
  next => exact part_0_1_4_21_48
  next => exact part_0_1_4_21_49
  next => exact part_0_1_4_21_50
  next => exact part_0_1_4_21_51
  next => exact part_0_1_4_21_52
  next => exact part_0_1_4_21_53
  next => exact part_0_1_4_21_54
  next => exact part_0_1_4_21_56
  next => exact part_0_1_4_21_57

theorem part_0_1_4_22_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,4,1,0] [32,34,35,38,49,50,51,52,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_22_32
  next => exact part_0_1_4_22_34
  next => exact part_0_1_4_22_35
  next => exact part_0_1_4_22_38
  next => exact part_0_1_4_22_49
  next => exact part_0_1_4_22_50
  next => exact part_0_1_4_22_51
  next => exact part_0_1_4_22_52
  next => exact part_0_1_4_22_53
  next => exact part_0_1_4_22_54
  next => exact part_0_1_4_22_55
  next => exact part_0_1_4_22_56
  next => exact part_0_1_4_22_57

theorem part_0_1_4_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,4,1,0] [32,33,35,36,37,40,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_23_32
  next => exact part_0_1_4_23_33
  next => exact part_0_1_4_23_35
  next => exact part_0_1_4_23_36
  next => exact part_0_1_4_23_37
  next => exact part_0_1_4_23_40
  next => exact part_0_1_4_23_51
  next => exact part_0_1_4_23_52
  next => exact part_0_1_4_23_53
  next => exact part_0_1_4_23_54
  next => exact part_0_1_4_23_55
  next => exact part_0_1_4_23_56
  next => exact part_0_1_4_23_57
  next => exact part_0_1_4_23_58

theorem part_0_1_4_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,4,1,0] [33,35,37,38,39,42,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_24_33
  next => exact part_0_1_4_24_35
  next => exact part_0_1_4_24_37
  next => exact part_0_1_4_24_38
  next => exact part_0_1_4_24_39
  next => exact part_0_1_4_24_42
  next => exact part_0_1_4_24_53
  next => exact part_0_1_4_24_54
  next => exact part_0_1_4_24_55
  next => exact part_0_1_4_24_56
  next => exact part_0_1_4_24_57
  next => exact part_0_1_4_24_58

theorem part_0_1_4_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,4,1,0] [34,35,36,38,39,40,41,44,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_25_34
  next => exact part_0_1_4_25_35
  next => exact part_0_1_4_25_36
  next => exact part_0_1_4_25_38
  next => exact part_0_1_4_25_39
  next => exact part_0_1_4_25_40
  next => exact part_0_1_4_25_41
  next => exact part_0_1_4_25_44
  next => exact part_0_1_4_25_55
  next => exact part_0_1_4_25_56
  next => exact part_0_1_4_25_57
  next => exact part_0_1_4_25_58

theorem part_0_1_4_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,4,1,0] [35,36,38,40,41,42,43,46,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_26_35
  next => exact part_0_1_4_26_36
  next => exact part_0_1_4_26_38
  next => exact part_0_1_4_26_40
  next => exact part_0_1_4_26_41
  next => exact part_0_1_4_26_42
  next => exact part_0_1_4_26_43
  next => exact part_0_1_4_26_46
  next => exact part_0_1_4_26_57
  next => exact part_0_1_4_26_58

theorem part_0_1_4_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_13
  next => exact part_0_1_4_14
  next => exact part_0_1_4_15
  next => exact part_0_1_4_16
  next => exact part_0_1_4_17
  next => exact part_0_1_4_18
  next => exact part_0_1_4_19
  next => exact part_0_1_4_20
  next => exact part_0_1_4_21
  next => exact part_0_1_4_22
  next => exact part_0_1_4_23
  next => exact part_0_1_4_24
  next => exact part_0_1_4_25
  next => exact part_0_1_4_26
  next => exact part_0_1_4_27
  next => exact part_0_1_4_28
  next => exact part_0_1_4_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4
