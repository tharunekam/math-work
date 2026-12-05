module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_11Tail0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_11_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,1,0] [29,34,43,44,45,49,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_26_29
  next => exact part_0_1_11_26_34
  next => exact part_0_1_11_26_43
  next => exact part_0_1_11_26_44
  next => exact part_0_1_11_26_45
  next => exact part_0_1_11_26_49
  next => exact part_0_1_11_26_54
  next => exact part_0_1_11_26_55
  next => exact part_0_1_11_26_57
  next => exact part_0_1_11_26_58

theorem part_0_1_11_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,11,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11_27_34
