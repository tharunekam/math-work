module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_7Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,2,0] [31,33,40,42,44,47,49,51,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_25_31
  next => exact part_0_2_7_25_33
  next => exact part_0_2_7_25_40
  next => exact part_0_2_7_25_42
  next => exact part_0_2_7_25_44
  next => exact part_0_2_7_25_47
  next => exact part_0_2_7_25_49
  next => exact part_0_2_7_25_51
  next => exact part_0_2_7_25_54
  next => exact part_0_2_7_25_56
  next => exact part_0_2_7_25_58

theorem part_0_2_7_26_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,7,2,0] [32,34,37,41,42,44,46,49,51,53,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_26_32
  next => exact part_0_2_7_26_34
  next => exact part_0_2_7_26_37
  next => exact part_0_2_7_26_41
  next => exact part_0_2_7_26_42
  next => exact part_0_2_7_26_44
  next => exact part_0_2_7_26_46
  next => exact part_0_2_7_26_49
  next => exact part_0_2_7_26_51
  next => exact part_0_2_7_26_53
  next => exact part_0_2_7_26_56
  next => exact part_0_2_7_26_58

theorem part_0_2_7_27_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,7,2,0] [33,35,38,43,44,46,48,51,53,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_27_33
  next => exact part_0_2_7_27_35
  next => exact part_0_2_7_27_38
  next => exact part_0_2_7_27_43
  next => exact part_0_2_7_27_44
  next => exact part_0_2_7_27_46
  next => exact part_0_2_7_27_48
  next => exact part_0_2_7_27_51
  next => exact part_0_2_7_27_53
  next => exact part_0_2_7_27_55
  next => exact part_0_2_7_27_58

theorem part_0_2_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,2,0] [13,15,18,20,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_13
  next => exact part_0_2_7_15
  next => exact part_0_2_7_18
  next => exact part_0_2_7_20
  next => exact part_0_2_7_22
  next => exact part_0_2_7_23
  next => exact part_0_2_7_24
  next => exact part_0_2_7_25
  next => exact part_0_2_7_26
  next => exact part_0_2_7_27
  next => exact part_0_2_7_28
  next => exact part_0_2_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_7
