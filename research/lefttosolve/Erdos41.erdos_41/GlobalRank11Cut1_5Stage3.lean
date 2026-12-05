module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_5Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,5,1,0] [25,29,33,38,42,43,45,46,47,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_18_25
  next => exact part_0_1_5_18_29
  next => exact part_0_1_5_18_33
  next => exact part_0_1_5_18_38
  next => exact part_0_1_5_18_42
  next => exact part_0_1_5_18_43
  next => exact part_0_1_5_18_45
  next => exact part_0_1_5_18_46
  next => exact part_0_1_5_18_47
  next => exact part_0_1_5_18_50
  next => exact part_0_1_5_18_51
  next => exact part_0_1_5_18_55
  next => exact part_0_1_5_18_56
  next => exact part_0_1_5_18_57
  next => exact part_0_1_5_18_58

theorem part_0_1_5_19_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,5,1,0] [30,31,35,40,44,45,46,48,49,50,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_19_30
  next => exact part_0_1_5_19_31
  next => exact part_0_1_5_19_35
  next => exact part_0_1_5_19_40
  next => exact part_0_1_5_19_44
  next => exact part_0_1_5_19_45
  next => exact part_0_1_5_19_46
  next => exact part_0_1_5_19_48
  next => exact part_0_1_5_19_49
  next => exact part_0_1_5_19_50
  next => exact part_0_1_5_19_53
  next => exact part_0_1_5_19_54
  next => exact part_0_1_5_19_58

theorem part_0_1_5_20_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,5,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5_20_42
