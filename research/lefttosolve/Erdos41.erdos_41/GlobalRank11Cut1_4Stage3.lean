module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_16_37
