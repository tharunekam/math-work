module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_8Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_8_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,8,1,0] [37,42,43,45,49,50,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_20_37
  next => exact part_0_1_8_20_42
  next => exact part_0_1_8_20_43
  next => exact part_0_1_8_20_45
  next => exact part_0_1_8_20_49
  next => exact part_0_1_8_20_50
  next => exact part_0_1_8_20_53
  next => exact part_0_1_8_20_54
  next => exact part_0_1_8_20_55
  next => exact part_0_1_8_20_56
  next => exact part_0_1_8_20_57

theorem part_0_1_8_21_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,8,1,0] [32,38,39,44,45,46,51,52,53,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_21_32
  next => exact part_0_1_8_21_38
  next => exact part_0_1_8_21_39
  next => exact part_0_1_8_21_44
  next => exact part_0_1_8_21_45
  next => exact part_0_1_8_21_46
  next => exact part_0_1_8_21_51
  next => exact part_0_1_8_21_52
  next => exact part_0_1_8_21_53
  next => exact part_0_1_8_21_56
  next => exact part_0_1_8_21_57
  next => exact part_0_1_8_21_58

theorem part_0_1_8_25_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,8,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_8_25_55
