module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_8Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_8_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,8,1,0] [30,31,39,40,41,47,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_18_30
  next => exact part_0_1_8_18_31
  next => exact part_0_1_8_18_39
  next => exact part_0_1_8_18_40
  next => exact part_0_1_8_18_41
  next => exact part_0_1_8_18_47
  next => exact part_0_1_8_18_48
  next => exact part_0_1_8_18_49
  next => exact part_0_1_8_18_50
  next => exact part_0_1_8_18_51
  next => exact part_0_1_8_18_55
  next => exact part_0_1_8_18_56
  next => exact part_0_1_8_18_57
  next => exact part_0_1_8_18_58

theorem part_0_1_8_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,8,1,0] [32,40,42,43,47,50,51,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_19_32
  next => exact part_0_1_8_19_40
  next => exact part_0_1_8_19_42
  next => exact part_0_1_8_19_43
  next => exact part_0_1_8_19_47
  next => exact part_0_1_8_19_50
  next => exact part_0_1_8_19_51
  next => exact part_0_1_8_19_52
  next => exact part_0_1_8_19_53
  next => exact part_0_1_8_19_54
  next => exact part_0_1_8_19_58

theorem part_0_1_8_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,8,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_8_20_55
