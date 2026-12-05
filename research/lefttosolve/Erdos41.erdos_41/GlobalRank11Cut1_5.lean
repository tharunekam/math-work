module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_12_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,5,1,0] [32,33,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_12_32
  next => exact part_0_1_5_12_33
  next => exact part_0_1_5_12_37
  next => exact part_0_1_5_12_38
  next => exact part_0_1_5_12_39
  next => exact part_0_1_5_12_40
  next => exact part_0_1_5_12_41
  next => exact part_0_1_5_12_42
  next => exact part_0_1_5_12_43
  next => exact part_0_1_5_12_44
  next => exact part_0_1_5_12_45
  next => exact part_0_1_5_12_46
  next => exact part_0_1_5_12_47
  next => exact part_0_1_5_12_48
  next => exact part_0_1_5_12_49
  next => exact part_0_1_5_12_50
  next => exact part_0_1_5_12_51
  next => exact part_0_1_5_12_52
  next => exact part_0_1_5_12_53
  next => exact part_0_1_5_12_54
  next => exact part_0_1_5_12_55
  next => exact part_0_1_5_12_56
  next => exact part_0_1_5_12_57
  next => exact part_0_1_5_12_58

theorem part_0_1_5_16_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,5,1,0] [29,34,39,40,41,44,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_16_29
  next => exact part_0_1_5_16_34
  next => exact part_0_1_5_16_39
  next => exact part_0_1_5_16_40
  next => exact part_0_1_5_16_41
  next => exact part_0_1_5_16_44
  next => exact part_0_1_5_16_45
  next => exact part_0_1_5_16_49
  next => exact part_0_1_5_16_50
  next => exact part_0_1_5_16_51
  next => exact part_0_1_5_16_52
  next => exact part_0_1_5_16_53
  next => exact part_0_1_5_16_54
  next => exact part_0_1_5_16_55
  next => exact part_0_1_5_16_56
  next => exact part_0_1_5_16_57
  next => exact part_0_1_5_16_58

theorem part_0_1_5_17_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,5,1,0] [31,36,40,42,43,44,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_17_31
  next => exact part_0_1_5_17_36
  next => exact part_0_1_5_17_40
  next => exact part_0_1_5_17_42
  next => exact part_0_1_5_17_43
  next => exact part_0_1_5_17_44
  next => exact part_0_1_5_17_47
  next => exact part_0_1_5_17_48
  next => exact part_0_1_5_17_52
  next => exact part_0_1_5_17_53
  next => exact part_0_1_5_17_54
  next => exact part_0_1_5_17_55
  next => exact part_0_1_5_17_56
  next => exact part_0_1_5_17_57
  next => exact part_0_1_5_17_58

theorem part_0_1_5_18_25_64 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [64,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_71 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [71,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_72 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [72,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_76 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [76,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_77 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [77,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_78 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [78,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_79 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [79,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_80 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [80,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_81 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [81,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_82 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [82,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_83 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [83,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_84 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [84,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_85 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [85,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_86 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [86,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_87 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [87,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_88 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [88,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_89 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [89,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_90 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [90,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_91 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [91,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_92 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [92,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_93 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [93,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_94 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [94,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_95 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [95,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_96 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [96,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_97 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [97,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_98 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [98,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_99 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [99,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25_100 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [100,25,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [25,18,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 5 5 [25,18,5,1,0] [64,71,72,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_18_25_64
  next => exact part_0_1_5_18_25_71
  next => exact part_0_1_5_18_25_72
  next => exact part_0_1_5_18_25_76
  next => exact part_0_1_5_18_25_77
  next => exact part_0_1_5_18_25_78
  next => exact part_0_1_5_18_25_79
  next => exact part_0_1_5_18_25_80
  next => exact part_0_1_5_18_25_81
  next => exact part_0_1_5_18_25_82
  next => exact part_0_1_5_18_25_83
  next => exact part_0_1_5_18_25_84
  next => exact part_0_1_5_18_25_85
  next => exact part_0_1_5_18_25_86
  next => exact part_0_1_5_18_25_87
  next => exact part_0_1_5_18_25_88
  next => exact part_0_1_5_18_25_89
  next => exact part_0_1_5_18_25_90
  next => exact part_0_1_5_18_25_91
  next => exact part_0_1_5_18_25_92
  next => exact part_0_1_5_18_25_93
  next => exact part_0_1_5_18_25_94
  next => exact part_0_1_5_18_25_95
  next => exact part_0_1_5_18_25_96
  next => exact part_0_1_5_18_25_97
  next => exact part_0_1_5_18_25_98
  next => exact part_0_1_5_18_25_99
  next => exact part_0_1_5_18_25_100

theorem part_0_1_5_18_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,5,1,0] [25,29,33,38,42,43,45,46,47,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_18_25
  next => exact part_0_1_5_18_29
  next => exact part_0_1_5_18_33
  next => exact part_0_1_5_18_38
  next => exact part_0_1_5_18_42
  next => exact part_0_1_5_18_43
  next => exact part_0_1_5_18_45
  next => exact part_0_1_5_18_46
  next => exact part_0_1_5_18_47
  next => exact part_0_1_5_18_50
  next => exact part_0_1_5_18_51
  next => exact part_0_1_5_18_55
  next => exact part_0_1_5_18_56
  next => exact part_0_1_5_18_57
  next => exact part_0_1_5_18_58

theorem part_0_1_5_19_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,5,1,0] [30,31,35,40,44,45,46,48,49,50,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_19_30
  next => exact part_0_1_5_19_31
  next => exact part_0_1_5_19_35
  next => exact part_0_1_5_19_40
  next => exact part_0_1_5_19_44
  next => exact part_0_1_5_19_45
  next => exact part_0_1_5_19_46
  next => exact part_0_1_5_19_48
  next => exact part_0_1_5_19_49
  next => exact part_0_1_5_19_50
  next => exact part_0_1_5_19_53
  next => exact part_0_1_5_19_54
  next => exact part_0_1_5_19_58

theorem part_0_1_5_20_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,5,1,0] [27,32,33,37,42,46,47,48,49,51,52,53,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_20_27
  next => exact part_0_1_5_20_32
  next => exact part_0_1_5_20_33
  next => exact part_0_1_5_20_37
  next => exact part_0_1_5_20_42
  next => exact part_0_1_5_20_46
  next => exact part_0_1_5_20_47
  next => exact part_0_1_5_20_48
  next => exact part_0_1_5_20_49
  next => exact part_0_1_5_20_51
  next => exact part_0_1_5_20_52
  next => exact part_0_1_5_20_53
  next => exact part_0_1_5_20_56
  next => exact part_0_1_5_20_57

theorem part_0_1_5_21_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,5,1,0] [28,34,35,39,44,48,49,50,51,52,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_21_28
  next => exact part_0_1_5_21_34
  next => exact part_0_1_5_21_35
  next => exact part_0_1_5_21_39
  next => exact part_0_1_5_21_44
  next => exact part_0_1_5_21_48
  next => exact part_0_1_5_21_49
  next => exact part_0_1_5_21_50
  next => exact part_0_1_5_21_51
  next => exact part_0_1_5_21_52
  next => exact part_0_1_5_21_54
  next => exact part_0_1_5_21_55
  next => exact part_0_1_5_21_56

theorem part_0_1_5_22_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,5,1,0] [29,36,37,41,46,50,51,52,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_22_29
  next => exact part_0_1_5_22_36
  next => exact part_0_1_5_22_37
  next => exact part_0_1_5_22_41
  next => exact part_0_1_5_22_46
  next => exact part_0_1_5_22_50
  next => exact part_0_1_5_22_51
  next => exact part_0_1_5_22_52
  next => exact part_0_1_5_22_53
  next => exact part_0_1_5_22_54
  next => exact part_0_1_5_22_55
  next => exact part_0_1_5_22_57
  next => exact part_0_1_5_22_58

theorem part_0_1_5_23_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,5,1,0] [30,35,38,39,43,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_23_30
  next => exact part_0_1_5_23_35
  next => exact part_0_1_5_23_38
  next => exact part_0_1_5_23_39
  next => exact part_0_1_5_23_43
  next => exact part_0_1_5_23_48
  next => exact part_0_1_5_23_52
  next => exact part_0_1_5_23_53
  next => exact part_0_1_5_23_54
  next => exact part_0_1_5_23_55
  next => exact part_0_1_5_23_56
  next => exact part_0_1_5_23_57
  next => exact part_0_1_5_23_58

theorem part_0_1_5_24_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,5,1,0] [31,35,37,40,41,45,50,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_24_31
  next => exact part_0_1_5_24_35
  next => exact part_0_1_5_24_37
  next => exact part_0_1_5_24_40
  next => exact part_0_1_5_24_41
  next => exact part_0_1_5_24_45
  next => exact part_0_1_5_24_50
  next => exact part_0_1_5_24_54
  next => exact part_0_1_5_24_55
  next => exact part_0_1_5_24_56
  next => exact part_0_1_5_24_57
  next => exact part_0_1_5_24_58

theorem part_0_1_5_25_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,5,1,0] [32,36,38,39,42,43,47,52,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_25_32
  next => exact part_0_1_5_25_36
  next => exact part_0_1_5_25_38
  next => exact part_0_1_5_25_39
  next => exact part_0_1_5_25_42
  next => exact part_0_1_5_25_43
  next => exact part_0_1_5_25_47
  next => exact part_0_1_5_25_52
  next => exact part_0_1_5_25_56
  next => exact part_0_1_5_25_57
  next => exact part_0_1_5_25_58

theorem part_0_1_5_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,5,1,0] [33,37,38,40,41,44,45,49,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_26_33
  next => exact part_0_1_5_26_37
  next => exact part_0_1_5_26_38
  next => exact part_0_1_5_26_40
  next => exact part_0_1_5_26_41
  next => exact part_0_1_5_26_44
  next => exact part_0_1_5_26_45
  next => exact part_0_1_5_26_49
  next => exact part_0_1_5_26_54
  next => exact part_0_1_5_26_58

theorem part_0_1_5_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [5,1,0] [12,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_12
  next => exact part_0_1_5_16
  next => exact part_0_1_5_17
  next => exact part_0_1_5_18
  next => exact part_0_1_5_19
  next => exact part_0_1_5_20
  next => exact part_0_1_5_21
  next => exact part_0_1_5_22
  next => exact part_0_1_5_23
  next => exact part_0_1_5_24
  next => exact part_0_1_5_25
  next => exact part_0_1_5_26
  next => exact part_0_1_5_27
  next => exact part_0_1_5_28
  next => exact part_0_1_5_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5
