module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage6

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_24_55
