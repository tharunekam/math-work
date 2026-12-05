module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Finish4

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false


theorem part_0_1_4_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_13
  next => exact part_0_1_4_14
  next => exact part_0_1_4_15
  next => exact part_0_1_4_16
  next => exact part_0_1_4_17
  next => exact part_0_1_4_18
  next => exact part_0_1_4_19
  next => exact part_0_1_4_20
  next => exact part_0_1_4_21
  next => exact part_0_1_4_22
  next => exact part_0_1_4_23
  next => exact part_0_1_4_24
  next => exact part_0_1_4_25
  next => exact part_0_1_4_26
  next => exact part_0_1_4_27
  next => exact part_0_1_4_28
  next => exact part_0_1_4_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4
