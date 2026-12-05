module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_10_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,10,1,0] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_13_40
  next => exact part_0_1_10_13_41
  next => exact part_0_1_10_13_42
  next => exact part_0_1_10_13_43
  next => exact part_0_1_10_13_44
  next => exact part_0_1_10_13_45
  next => exact part_0_1_10_13_46
  next => exact part_0_1_10_13_47
  next => exact part_0_1_10_13_48
  next => exact part_0_1_10_13_49
  next => exact part_0_1_10_13_50
  next => exact part_0_1_10_13_51
  next => exact part_0_1_10_13_52
  next => exact part_0_1_10_13_53
  next => exact part_0_1_10_13_54
  next => exact part_0_1_10_13_55
  next => exact part_0_1_10_13_56
  next => exact part_0_1_10_13_57
  next => exact part_0_1_10_13_58

theorem part_0_1_10_14_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,10,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_10_14_55
