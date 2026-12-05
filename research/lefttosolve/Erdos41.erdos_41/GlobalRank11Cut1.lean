module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4
public import GlobalRank11Cut1_5
public import GlobalRank11Cut1_6
public import GlobalRank11Cut1_7
public import GlobalRank11Cut1_8
public import GlobalRank11Cut1_9
public import GlobalRank11Cut1_10
public import GlobalRank11Cut1_11
public import GlobalRank11Cut1_12

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 9 2 [1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 8 2 [1,0] [4,5,6,7,8,9,10,11,12] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4
  next => exact part_0_1_5
  next => exact part_0_1_6
  next => exact part_0_1_7
  next => exact part_0_1_8
  next => exact part_0_1_9
  next => exact part_0_1_10
  next => exact part_0_1_11
  next => exact part_0_1_12

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1
