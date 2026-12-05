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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11_17_36
