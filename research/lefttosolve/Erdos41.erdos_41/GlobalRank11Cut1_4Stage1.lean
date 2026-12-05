module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_15_24_87
