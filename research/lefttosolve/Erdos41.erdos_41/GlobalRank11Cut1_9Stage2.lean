module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_9Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_9_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,9,1,0] [33,34,35,43,44,45,46,52,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_20_33
  next => exact part_0_1_9_20_34
  next => exact part_0_1_9_20_35
  next => exact part_0_1_9_20_43
  next => exact part_0_1_9_20_44
  next => exact part_0_1_9_20_45
  next => exact part_0_1_9_20_46
  next => exact part_0_1_9_20_52
  next => exact part_0_1_9_20_53
  next => exact part_0_1_9_20_54
  next => exact part_0_1_9_20_55
  next => exact part_0_1_9_20_56
  next => exact part_0_1_9_20_57

theorem part_0_1_9_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,9,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,9,1,0] [35,36,44,46,47,48,52,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_9_21_35
  next => exact part_0_1_9_21_36
  next => exact part_0_1_9_21_44
  next => exact part_0_1_9_21_46
  next => exact part_0_1_9_21_47
  next => exact part_0_1_9_21_48
  next => exact part_0_1_9_21_52
  next => exact part_0_1_9_21_55
  next => exact part_0_1_9_21_56
  next => exact part_0_1_9_21_57
  next => exact part_0_1_9_21_58

theorem part_0_1_9_22_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,9,1,0]=true := by
  decide +kernel

theorem part_0_1_9_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,9,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_9_22_49
