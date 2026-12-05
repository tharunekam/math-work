module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_12_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,12,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,12,2,0] [44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_12_15_44
  next => exact part_0_2_12_15_46
  next => exact part_0_2_12_15_47
  next => exact part_0_2_12_15_48
  next => exact part_0_2_12_15_49
  next => exact part_0_2_12_15_50
  next => exact part_0_2_12_15_51
  next => exact part_0_2_12_15_52
  next => exact part_0_2_12_15_53
  next => exact part_0_2_12_15_54
  next => exact part_0_2_12_15_55
  next => exact part_0_2_12_15_56
  next => exact part_0_2_12_15_57
  next => exact part_0_2_12_15_58

theorem part_0_2_12_19_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,12,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,12,2,0] [30,35,37,42,44,47,49,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_12_19_30
  next => exact part_0_2_12_19_35
  next => exact part_0_2_12_19_37
  next => exact part_0_2_12_19_42
  next => exact part_0_2_12_19_44
  next => exact part_0_2_12_19_47
  next => exact part_0_2_12_19_49
  next => exact part_0_2_12_19_51
  next => exact part_0_2_12_19_52
  next => exact part_0_2_12_19_54
  next => exact part_0_2_12_19_56
  next => exact part_0_2_12_19_58

theorem part_0_2_12_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,12,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,12,2,0] [30,38,39,40,41,49,50,51,52,53] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_12_23_30
  next => exact part_0_2_12_23_38
  next => exact part_0_2_12_23_39
  next => exact part_0_2_12_23_40
  next => exact part_0_2_12_23_41
  next => exact part_0_2_12_23_49
  next => exact part_0_2_12_23_50
  next => exact part_0_2_12_23_51
  next => exact part_0_2_12_23_52
  next => exact part_0_2_12_23_53

theorem part_0_2_12_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,12,2,0]=true := by
  decide +kernel

theorem part_0_2_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [12,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [12,2,0] [15,19,21,23,25,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_12_15
  next => exact part_0_2_12_19
  next => exact part_0_2_12_21
  next => exact part_0_2_12_23
  next => exact part_0_2_12_25
  next => exact part_0_2_12_27
  next => exact part_0_2_12_28
  next => exact part_0_2_12_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_12
