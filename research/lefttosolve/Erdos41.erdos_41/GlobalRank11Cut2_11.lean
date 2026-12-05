module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_11Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_11_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,2,0] [34,36,40,42,45,47,49,51,53,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_26_34
  next => exact part_0_2_11_26_36
  next => exact part_0_2_11_26_40
  next => exact part_0_2_11_26_42
  next => exact part_0_2_11_26_45
  next => exact part_0_2_11_26_47
  next => exact part_0_2_11_26_49
  next => exact part_0_2_11_26_51
  next => exact part_0_2_11_26_53
  next => exact part_0_2_11_26_55
  next => exact part_0_2_11_26_57
  next => exact part_0_2_11_26_58

theorem part_0_2_11_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,11,2,0] [30,37,39,42,44,46,48,51,53,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_27_30
  next => exact part_0_2_11_27_37
  next => exact part_0_2_11_27_39
  next => exact part_0_2_11_27_42
  next => exact part_0_2_11_27_44
  next => exact part_0_2_11_27_46
  next => exact part_0_2_11_27_48
  next => exact part_0_2_11_27_51
  next => exact part_0_2_11_27_53
  next => exact part_0_2_11_27_55
  next => exact part_0_2_11_27_57
  next => exact part_0_2_11_27_58

theorem part_0_2_11_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [11,2,0] [14,16,17,19,21,23,25,26,27,28] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_14
  next => exact part_0_2_11_16
  next => exact part_0_2_11_17
  next => exact part_0_2_11_19
  next => exact part_0_2_11_21
  next => exact part_0_2_11_23
  next => exact part_0_2_11_25
  next => exact part_0_2_11_26
  next => exact part_0_2_11_27
  next => exact part_0_2_11_28

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_11
