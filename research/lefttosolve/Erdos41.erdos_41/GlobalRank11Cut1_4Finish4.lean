module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Finish3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false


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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_28
