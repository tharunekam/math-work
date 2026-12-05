module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_4Stage5

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,4,3,0] [34,35,37,38,39,40,41,52,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_25_34
  next => exact part_0_3_4_25_35
  next => exact part_0_3_4_25_37
  next => exact part_0_3_4_25_38
  next => exact part_0_3_4_25_39
  next => exact part_0_3_4_25_40
  next => exact part_0_3_4_25_41
  next => exact part_0_3_4_25_52
  next => exact part_0_3_4_25_55
  next => exact part_0_3_4_25_56
  next => exact part_0_3_4_25_57
  next => exact part_0_3_4_25_58

theorem part_0_3_4_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,4,3,0] [35,36,38,40,41,42,43,54,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_26_35
  next => exact part_0_3_4_26_36
  next => exact part_0_3_4_26_38
  next => exact part_0_3_4_26_40
  next => exact part_0_3_4_26_41
  next => exact part_0_3_4_26_42
  next => exact part_0_3_4_26_43
  next => exact part_0_3_4_26_54
  next => exact part_0_3_4_26_57
  next => exact part_0_3_4_26_58

theorem part_0_3_4_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,4,3,0] [36,37,38,40,41,42,43,44,45,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_27_36
  next => exact part_0_3_4_27_37
  next => exact part_0_3_4_27_38
  next => exact part_0_3_4_27_40
  next => exact part_0_3_4_27_41
  next => exact part_0_3_4_27_42
  next => exact part_0_3_4_27_43
  next => exact part_0_3_4_27_44
  next => exact part_0_3_4_27_45
  next => exact part_0_3_4_27_56

theorem part_0_3_4_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [4,3,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_13
  next => exact part_0_3_4_14
  next => exact part_0_3_4_15
  next => exact part_0_3_4_16
  next => exact part_0_3_4_17
  next => exact part_0_3_4_18
  next => exact part_0_3_4_19
  next => exact part_0_3_4_20
  next => exact part_0_3_4_21
  next => exact part_0_3_4_22
  next => exact part_0_3_4_23
  next => exact part_0_3_4_24
  next => exact part_0_3_4_25
  next => exact part_0_3_4_26
  next => exact part_0_3_4_27
  next => exact part_0_3_4_28
  next => exact part_0_3_4_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4
