module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_5Stage4

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_5_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,5,3,0] [35,37,38,40,41,43,48,53,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_26_35
  next => exact part_0_3_5_26_37
  next => exact part_0_3_5_26_38
  next => exact part_0_3_5_26_40
  next => exact part_0_3_5_26_41
  next => exact part_0_3_5_26_43
  next => exact part_0_3_5_26_48
  next => exact part_0_3_5_26_53
  next => exact part_0_3_5_26_56
  next => exact part_0_3_5_26_58

theorem part_0_3_5_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,5,3,0] [36,40,41,42,43,45,50,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_27_36
  next => exact part_0_3_5_27_40
  next => exact part_0_3_5_27_41
  next => exact part_0_3_5_27_42
  next => exact part_0_3_5_27_43
  next => exact part_0_3_5_27_45
  next => exact part_0_3_5_27_50
  next => exact part_0_3_5_27_55
  next => exact part_0_3_5_27_58

theorem part_0_3_5_28_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,28,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [28,5,3,0] [37,39,40,41,43,44,45,47,52,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_28_37
  next => exact part_0_3_5_28_39
  next => exact part_0_3_5_28_40
  next => exact part_0_3_5_28_41
  next => exact part_0_3_5_28_43
  next => exact part_0_3_5_28_44
  next => exact part_0_3_5_28_45
  next => exact part_0_3_5_28_47
  next => exact part_0_3_5_28_52
  next => exact part_0_3_5_28_57

theorem part_0_3_5_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [5,3,0] [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_14
  next => exact part_0_3_5_16
  next => exact part_0_3_5_17
  next => exact part_0_3_5_18
  next => exact part_0_3_5_19
  next => exact part_0_3_5_20
  next => exact part_0_3_5_21
  next => exact part_0_3_5_22
  next => exact part_0_3_5_23
  next => exact part_0_3_5_24
  next => exact part_0_3_5_25
  next => exact part_0_3_5_26
  next => exact part_0_3_5_27
  next => exact part_0_3_5_28
  next => exact part_0_3_5_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_5
