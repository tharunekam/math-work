module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_7Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_7_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,7,1,0] [30,35,36,37,41,42,43,47,48,49,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_26_30
  next => exact part_0_1_7_26_35
  next => exact part_0_1_7_26_36
  next => exact part_0_1_7_26_37
  next => exact part_0_1_7_26_41
  next => exact part_0_1_7_26_42
  next => exact part_0_1_7_26_43
  next => exact part_0_1_7_26_47
  next => exact part_0_1_7_26_48
  next => exact part_0_1_7_26_49
  next => exact part_0_1_7_26_54
  next => exact part_0_1_7_26_55
  next => exact part_0_1_7_26_56

theorem part_0_1_7_27_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,7,1,0] [31,36,38,42,43,44,45,49,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_27_31
  next => exact part_0_1_7_27_36
  next => exact part_0_1_7_27_38
  next => exact part_0_1_7_27_42
  next => exact part_0_1_7_27_43
  next => exact part_0_1_7_27_44
  next => exact part_0_1_7_27_45
  next => exact part_0_1_7_27_49
  next => exact part_0_1_7_27_50
  next => exact part_0_1_7_27_51
  next => exact part_0_1_7_27_56
  next => exact part_0_1_7_27_57
  next => exact part_0_1_7_27_58

theorem part_0_1_7_28_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [28,7,1,0] [32,37,38,39,44,45,46,47,51,52,53,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_28_32
  next => exact part_0_1_7_28_37
  next => exact part_0_1_7_28_38
  next => exact part_0_1_7_28_39
  next => exact part_0_1_7_28_44
  next => exact part_0_1_7_28_45
  next => exact part_0_1_7_28_46
  next => exact part_0_1_7_28_47
  next => exact part_0_1_7_28_51
  next => exact part_0_1_7_28_52
  next => exact part_0_1_7_28_53
  next => exact part_0_1_7_28_58

theorem part_0_1_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,1,0] [11,16,17,18,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_11
  next => exact part_0_1_7_16
  next => exact part_0_1_7_17
  next => exact part_0_1_7_18
  next => exact part_0_1_7_22
  next => exact part_0_1_7_23
  next => exact part_0_1_7_24
  next => exact part_0_1_7_25
  next => exact part_0_1_7_26
  next => exact part_0_1_7_27
  next => exact part_0_1_7_28
  next => exact part_0_1_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_7
