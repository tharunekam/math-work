module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_5Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,5,1,0] [27,32,33,37,42,46,47,48,49,51,52,53,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_20_27
  next => exact part_0_1_5_20_32
  next => exact part_0_1_5_20_33
  next => exact part_0_1_5_20_37
  next => exact part_0_1_5_20_42
  next => exact part_0_1_5_20_46
  next => exact part_0_1_5_20_47
  next => exact part_0_1_5_20_48
  next => exact part_0_1_5_20_49
  next => exact part_0_1_5_20_51
  next => exact part_0_1_5_20_52
  next => exact part_0_1_5_20_53
  next => exact part_0_1_5_20_56
  next => exact part_0_1_5_20_57

theorem part_0_1_5_21_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,5,1,0] [28,34,35,39,44,48,49,50,51,52,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_21_28
  next => exact part_0_1_5_21_34
  next => exact part_0_1_5_21_35
  next => exact part_0_1_5_21_39
  next => exact part_0_1_5_21_44
  next => exact part_0_1_5_21_48
  next => exact part_0_1_5_21_49
  next => exact part_0_1_5_21_50
  next => exact part_0_1_5_21_51
  next => exact part_0_1_5_21_52
  next => exact part_0_1_5_21_54
  next => exact part_0_1_5_21_55
  next => exact part_0_1_5_21_56

theorem part_0_1_5_22_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,5,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5_22_50
