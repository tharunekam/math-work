module
prelude
public import FrontierCachedSplit
public import GlobalRank10Cut1
public import GlobalRank10Cut2
public import GlobalRank10Cut3

@[expose] public section
namespace Erdos41.GlobalRank10Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0 : FrontierCachedSearch.run 419 (fun i => (215*i^3-1)/512) 9 1 [0]=true := by
  apply FrontierCachedSplit.children 419 (fun i => (215*i^3-1)/512) 8 1 [0] [1,2,3] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  next => exact part_0_1
  next => exact part_0_2
  next => exact part_0_3

end Erdos41.GlobalRank10Certificate
#print axioms Erdos41.GlobalRank10Certificate.part_0
