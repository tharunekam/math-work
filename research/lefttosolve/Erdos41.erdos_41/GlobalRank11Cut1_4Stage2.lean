module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_15_57
