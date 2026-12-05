module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_5Stage5

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,5,1,0] [31,35,37,40,41,45,50,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_24_31
  next => exact part_0_1_5_24_35
  next => exact part_0_1_5_24_37
  next => exact part_0_1_5_24_40
  next => exact part_0_1_5_24_41
  next => exact part_0_1_5_24_45
  next => exact part_0_1_5_24_50
  next => exact part_0_1_5_24_54
  next => exact part_0_1_5_24_55
  next => exact part_0_1_5_24_56
  next => exact part_0_1_5_24_57
  next => exact part_0_1_5_24_58

theorem part_0_1_5_25_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,5,1,0] [32,36,38,39,42,43,47,52,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_25_32
  next => exact part_0_1_5_25_36
  next => exact part_0_1_5_25_38
  next => exact part_0_1_5_25_39
  next => exact part_0_1_5_25_42
  next => exact part_0_1_5_25_43
  next => exact part_0_1_5_25_47
  next => exact part_0_1_5_25_52
  next => exact part_0_1_5_25_56
  next => exact part_0_1_5_25_57
  next => exact part_0_1_5_25_58

theorem part_0_1_5_26_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,5,1,0] [33,37,38,40,41,44,45,49,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_26_33
  next => exact part_0_1_5_26_37
  next => exact part_0_1_5_26_38
  next => exact part_0_1_5_26_40
  next => exact part_0_1_5_26_41
  next => exact part_0_1_5_26_44
  next => exact part_0_1_5_26_45
  next => exact part_0_1_5_26_49
  next => exact part_0_1_5_26_54
  next => exact part_0_1_5_26_58

theorem part_0_1_5_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [5,1,0] [12,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_12
  next => exact part_0_1_5_16
  next => exact part_0_1_5_17
  next => exact part_0_1_5_18
  next => exact part_0_1_5_19
  next => exact part_0_1_5_20
  next => exact part_0_1_5_21
  next => exact part_0_1_5_22
  next => exact part_0_1_5_23
  next => exact part_0_1_5_24
  next => exact part_0_1_5_25
  next => exact part_0_1_5_26
  next => exact part_0_1_5_27
  next => exact part_0_1_5_28
  next => exact part_0_1_5_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5
