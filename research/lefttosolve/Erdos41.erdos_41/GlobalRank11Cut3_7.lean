module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_7Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,3,0] [28,38,41,44,45,48,51,52,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_23_28
  next => exact part_0_3_7_23_38
  next => exact part_0_3_7_23_41
  next => exact part_0_3_7_23_44
  next => exact part_0_3_7_23_45
  next => exact part_0_3_7_23_48
  next => exact part_0_3_7_23_51
  next => exact part_0_3_7_23_52
  next => exact part_0_3_7_23_54
  next => exact part_0_3_7_23_56
  next => exact part_0_3_7_23_57
  next => exact part_0_3_7_23_58

theorem part_0_3_7_24_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,3,0] [29,33,39,40,43,46,47,50,53,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_24_29
  next => exact part_0_3_7_24_33
  next => exact part_0_3_7_24_39
  next => exact part_0_3_7_24_40
  next => exact part_0_3_7_24_43
  next => exact part_0_3_7_24_46
  next => exact part_0_3_7_24_47
  next => exact part_0_3_7_24_50
  next => exact part_0_3_7_24_53
  next => exact part_0_3_7_24_54
  next => exact part_0_3_7_24_56
  next => exact part_0_3_7_24_57

theorem part_0_3_7_25_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,3,0] [30,37,38,41,42,45,48,49,52,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_25_30
  next => exact part_0_3_7_25_37
  next => exact part_0_3_7_25_38
  next => exact part_0_3_7_25_41
  next => exact part_0_3_7_25_42
  next => exact part_0_3_7_25_45
  next => exact part_0_3_7_25_48
  next => exact part_0_3_7_25_49
  next => exact part_0_3_7_25_52
  next => exact part_0_3_7_25_55
  next => exact part_0_3_7_25_56
  next => exact part_0_3_7_25_58

theorem part_0_3_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,3,0] [12,16,19,20,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_12
  next => exact part_0_3_7_16
  next => exact part_0_3_7_19
  next => exact part_0_3_7_20
  next => exact part_0_3_7_22
  next => exact part_0_3_7_23
  next => exact part_0_3_7_24
  next => exact part_0_3_7_25
  next => exact part_0_3_7_26
  next => exact part_0_3_7_27
  next => exact part_0_3_7_28
  next => exact part_0_3_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_7
