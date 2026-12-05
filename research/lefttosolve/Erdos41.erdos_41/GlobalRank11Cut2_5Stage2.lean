module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_5Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,5,2,0] [30,35,40,42,43,45,46,48,51,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_18_30
  next => exact part_0_2_5_18_35
  next => exact part_0_2_5_18_40
  next => exact part_0_2_5_18_42
  next => exact part_0_2_5_18_43
  next => exact part_0_2_5_18_45
  next => exact part_0_2_5_18_46
  next => exact part_0_2_5_18_48
  next => exact part_0_2_5_18_51
  next => exact part_0_2_5_18_53
  next => exact part_0_2_5_18_55
  next => exact part_0_2_5_18_56
  next => exact part_0_2_5_18_57
  next => exact part_0_2_5_18_58

theorem part_0_2_5_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,5,2,0] [32,37,42,44,45,46,48,49,51,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_19_32
  next => exact part_0_2_5_19_37
  next => exact part_0_2_5_19_42
  next => exact part_0_2_5_19_44
  next => exact part_0_2_5_19_45
  next => exact part_0_2_5_19_46
  next => exact part_0_2_5_19_48
  next => exact part_0_2_5_19_49
  next => exact part_0_2_5_19_51
  next => exact part_0_2_5_19_54
  next => exact part_0_2_5_19_56
  next => exact part_0_2_5_19_58

theorem part_0_2_5_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,5,2,0] [31,34,39,44,46,47,48,49,51,52,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_20_31
  next => exact part_0_2_5_20_34
  next => exact part_0_2_5_20_39
  next => exact part_0_2_5_20_44
  next => exact part_0_2_5_20_46
  next => exact part_0_2_5_20_47
  next => exact part_0_2_5_20_48
  next => exact part_0_2_5_20_49
  next => exact part_0_2_5_20_51
  next => exact part_0_2_5_20_52
  next => exact part_0_2_5_20_54
  next => exact part_0_2_5_20_57

theorem part_0_2_5_21_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,5,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_5_21_33
