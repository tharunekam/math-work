module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_11Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11_24_40
