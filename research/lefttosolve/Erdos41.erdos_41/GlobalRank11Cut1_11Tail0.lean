module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_11Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_11_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,11,1,0] [28,30,39,40,41,42,43,51,52,53,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_24_28
  next => exact part_0_1_11_24_30
  next => exact part_0_1_11_24_39
  next => exact part_0_1_11_24_40
  next => exact part_0_1_11_24_41
  next => exact part_0_1_11_24_42
  next => exact part_0_1_11_24_43
  next => exact part_0_1_11_24_51
  next => exact part_0_1_11_24_52
  next => exact part_0_1_11_24_53
  next => exact part_0_1_11_24_54
  next => exact part_0_1_11_24_55
  next => exact part_0_1_11_24_56

theorem part_0_1_11_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,26,11,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11_26_29
