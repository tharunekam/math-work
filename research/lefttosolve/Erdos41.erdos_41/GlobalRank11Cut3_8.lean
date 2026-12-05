module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_8Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_8_26_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,3,0] [27,33,38,40,43,45,48,50,51,53,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_26_27
  next => exact part_0_3_8_26_33
  next => exact part_0_3_8_26_38
  next => exact part_0_3_8_26_40
  next => exact part_0_3_8_26_43
  next => exact part_0_3_8_26_45
  next => exact part_0_3_8_26_48
  next => exact part_0_3_8_26_50
  next => exact part_0_3_8_26_51
  next => exact part_0_3_8_26_53
  next => exact part_0_3_8_26_56
  next => exact part_0_3_8_26_58

theorem part_0_3_8_27_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,3,0] [28,34,36,42,44,45,47,50,52,53,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_27_28
  next => exact part_0_3_8_27_34
  next => exact part_0_3_8_27_36
  next => exact part_0_3_8_27_42
  next => exact part_0_3_8_27_44
  next => exact part_0_3_8_27_45
  next => exact part_0_3_8_27_47
  next => exact part_0_3_8_27_50
  next => exact part_0_3_8_27_52
  next => exact part_0_3_8_27_53
  next => exact part_0_3_8_27_55
  next => exact part_0_3_8_27_58

theorem part_0_3_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,3,0] [15,17,20,22,23,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_15
  next => exact part_0_3_8_17
  next => exact part_0_3_8_20
  next => exact part_0_3_8_22
  next => exact part_0_3_8_23
  next => exact part_0_3_8_25
  next => exact part_0_3_8_26
  next => exact part_0_3_8_27
  next => exact part_0_3_8_28
  next => exact part_0_3_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_8
