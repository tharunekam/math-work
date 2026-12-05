module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_8Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_8_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,8,2,0] [30,32,38,43,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_25_30
  next => exact part_0_2_8_25_32
  next => exact part_0_2_8_25_38
  next => exact part_0_2_8_25_43
  next => exact part_0_2_8_25_45
  next => exact part_0_2_8_25_47
  next => exact part_0_2_8_25_49
  next => exact part_0_2_8_25_51
  next => exact part_0_2_8_25_53
  next => exact part_0_2_8_25_55
  next => exact part_0_2_8_25_57

theorem part_0_2_8_26_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,2,0] [31,33,37,41,43,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_26_31
  next => exact part_0_2_8_26_33
  next => exact part_0_2_8_26_37
  next => exact part_0_2_8_26_41
  next => exact part_0_2_8_26_43
  next => exact part_0_2_8_26_45
  next => exact part_0_2_8_26_47
  next => exact part_0_2_8_26_49
  next => exact part_0_2_8_26_51
  next => exact part_0_2_8_26_53
  next => exact part_0_2_8_26_55
  next => exact part_0_2_8_26_57

theorem part_0_2_8_27_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,2,0] [32,34,36,42,45,47,49,51,53,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_27_32
  next => exact part_0_2_8_27_34
  next => exact part_0_2_8_27_36
  next => exact part_0_2_8_27_42
  next => exact part_0_2_8_27_45
  next => exact part_0_2_8_27_47
  next => exact part_0_2_8_27_49
  next => exact part_0_2_8_27_51
  next => exact part_0_2_8_27_53
  next => exact part_0_2_8_27_55
  next => exact part_0_2_8_27_57

theorem part_0_2_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,2,0] [13,15,17,19,21,23,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_13
  next => exact part_0_2_8_15
  next => exact part_0_2_8_17
  next => exact part_0_2_8_19
  next => exact part_0_2_8_21
  next => exact part_0_2_8_23
  next => exact part_0_2_8_25
  next => exact part_0_2_8_26
  next => exact part_0_2_8_27
  next => exact part_0_2_8_28
  next => exact part_0_2_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_8
