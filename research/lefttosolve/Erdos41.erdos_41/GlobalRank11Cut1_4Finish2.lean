module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Finish1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false


theorem part_0_1_4_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,4,1,0] [34,35,36,38,39,40,41,44,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_25_34
  next => exact part_0_1_4_25_35
  next => exact part_0_1_4_25_36
  next => exact part_0_1_4_25_38
  next => exact part_0_1_4_25_39
  next => exact part_0_1_4_25_40
  next => exact part_0_1_4_25_41
  next => exact part_0_1_4_25_44
  next => exact part_0_1_4_25_55
  next => exact part_0_1_4_25_56
  next => exact part_0_1_4_25_57
  next => exact part_0_1_4_25_58

theorem part_0_1_4_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,4,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_26_35
