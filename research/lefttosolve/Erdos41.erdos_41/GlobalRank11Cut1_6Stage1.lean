module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_6Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_6_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,6,1,0] [32,37,40,41,42,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_15_32
  next => exact part_0_1_6_15_37
  next => exact part_0_1_6_15_40
  next => exact part_0_1_6_15_41
  next => exact part_0_1_6_15_42
  next => exact part_0_1_6_15_46
  next => exact part_0_1_6_15_47
  next => exact part_0_1_6_15_48
  next => exact part_0_1_6_15_49
  next => exact part_0_1_6_15_50
  next => exact part_0_1_6_15_51
  next => exact part_0_1_6_15_52
  next => exact part_0_1_6_15_53
  next => exact part_0_1_6_15_54
  next => exact part_0_1_6_15_55
  next => exact part_0_1_6_15_56
  next => exact part_0_1_6_15_57
  next => exact part_0_1_6_15_58

theorem part_0_1_6_19_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,6,1,0] [34,35,40,41,46,47,48,49,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_19_34
  next => exact part_0_1_6_19_35
  next => exact part_0_1_6_19_40
  next => exact part_0_1_6_19_41
  next => exact part_0_1_6_19_46
  next => exact part_0_1_6_19_47
  next => exact part_0_1_6_19_48
  next => exact part_0_1_6_19_49
  next => exact part_0_1_6_19_52
  next => exact part_0_1_6_19_53
  next => exact part_0_1_6_19_54
  next => exact part_0_1_6_19_58

theorem part_0_1_6_20_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,6,1,0] [36,37,42,43,47,49,50,51,52,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_20_36
  next => exact part_0_1_6_20_37
  next => exact part_0_1_6_20_42
  next => exact part_0_1_6_20_43
  next => exact part_0_1_6_20_47
  next => exact part_0_1_6_20_49
  next => exact part_0_1_6_20_50
  next => exact part_0_1_6_20_51
  next => exact part_0_1_6_20_52
  next => exact part_0_1_6_20_55
  next => exact part_0_1_6_20_56
  next => exact part_0_1_6_20_57

theorem part_0_1_6_21_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,6,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_6_21_39
