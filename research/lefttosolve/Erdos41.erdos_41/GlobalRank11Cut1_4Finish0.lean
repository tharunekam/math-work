module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage7

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false


theorem part_0_1_4_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,4,1,0] [33,35,37,38,39,42,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_24_33
  next => exact part_0_1_4_24_35
  next => exact part_0_1_4_24_37
  next => exact part_0_1_4_24_38
  next => exact part_0_1_4_24_39
  next => exact part_0_1_4_24_42
  next => exact part_0_1_4_24_53
  next => exact part_0_1_4_24_54
  next => exact part_0_1_4_24_55
  next => exact part_0_1_4_24_56
  next => exact part_0_1_4_24_57
  next => exact part_0_1_4_24_58

theorem part_0_1_4_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,4,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_25_35
