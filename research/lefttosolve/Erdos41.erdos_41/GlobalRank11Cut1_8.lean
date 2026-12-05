module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_8Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_8_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,8,1,0] [28,30,36,38,44,45,46,47,52,53,54,55] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_25_28
  next => exact part_0_1_8_25_30
  next => exact part_0_1_8_25_36
  next => exact part_0_1_8_25_38
  next => exact part_0_1_8_25_44
  next => exact part_0_1_8_25_45
  next => exact part_0_1_8_25_46
  next => exact part_0_1_8_25_47
  next => exact part_0_1_8_25_52
  next => exact part_0_1_8_25_53
  next => exact part_0_1_8_25_54
  next => exact part_0_1_8_25_55

theorem part_0_1_8_26_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,1,0] [29,31,38,46,47,48,49,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_26_29
  next => exact part_0_1_8_26_31
  next => exact part_0_1_8_26_38
  next => exact part_0_1_8_26_46
  next => exact part_0_1_8_26_47
  next => exact part_0_1_8_26_48
  next => exact part_0_1_8_26_49
  next => exact part_0_1_8_26_54
  next => exact part_0_1_8_26_55
  next => exact part_0_1_8_26_56
  next => exact part_0_1_8_26_57

theorem part_0_1_8_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,1,0] [30,32,37,44,48,49,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_27_30
  next => exact part_0_1_8_27_32
  next => exact part_0_1_8_27_37
  next => exact part_0_1_8_27_44
  next => exact part_0_1_8_27_48
  next => exact part_0_1_8_27_49
  next => exact part_0_1_8_27_50
  next => exact part_0_1_8_27_51
  next => exact part_0_1_8_27_56
  next => exact part_0_1_8_27_57
  next => exact part_0_1_8_27_58

theorem part_0_1_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,1,0] [11,13,18,19,20,21,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_11
  next => exact part_0_1_8_13
  next => exact part_0_1_8_18
  next => exact part_0_1_8_19
  next => exact part_0_1_8_20
  next => exact part_0_1_8_21
  next => exact part_0_1_8_25
  next => exact part_0_1_8_26
  next => exact part_0_1_8_27
  next => exact part_0_1_8_28
  next => exact part_0_1_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_8
