module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_9Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_9_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,9,2,0] [38,40,42,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_15_38
  next => exact part_0_2_9_15_40
  next => exact part_0_2_9_15_42
  next => exact part_0_2_9_15_44
  next => exact part_0_2_9_15_46
  next => exact part_0_2_9_15_47
  next => exact part_0_2_9_15_48
  next => exact part_0_2_9_15_49
  next => exact part_0_2_9_15_50
  next => exact part_0_2_9_15_51
  next => exact part_0_2_9_15_52
  next => exact part_0_2_9_15_53
  next => exact part_0_2_9_15_54
  next => exact part_0_2_9_15_55
  next => exact part_0_2_9_15_56
  next => exact part_0_2_9_15_57
  next => exact part_0_2_9_15_58

theorem part_0_2_9_17_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,9,2,0] [29,37,38,44,45,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_17_29
  next => exact part_0_2_9_17_37
  next => exact part_0_2_9_17_38
  next => exact part_0_2_9_17_44
  next => exact part_0_2_9_17_45
  next => exact part_0_2_9_17_46
  next => exact part_0_2_9_17_48
  next => exact part_0_2_9_17_50
  next => exact part_0_2_9_17_52
  next => exact part_0_2_9_17_53
  next => exact part_0_2_9_17_54
  next => exact part_0_2_9_17_55
  next => exact part_0_2_9_17_56
  next => exact part_0_2_9_17_57
  next => exact part_0_2_9_17_58

theorem part_0_2_9_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,9,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_9_19_56
