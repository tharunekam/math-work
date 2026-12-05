module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_8Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_8_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,8,2,0] [33,39,40,42,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_15_33
  next => exact part_0_2_8_15_39
  next => exact part_0_2_8_15_40
  next => exact part_0_2_8_15_42
  next => exact part_0_2_8_15_44
  next => exact part_0_2_8_15_46
  next => exact part_0_2_8_15_47
  next => exact part_0_2_8_15_48
  next => exact part_0_2_8_15_49
  next => exact part_0_2_8_15_50
  next => exact part_0_2_8_15_51
  next => exact part_0_2_8_15_52
  next => exact part_0_2_8_15_53
  next => exact part_0_2_8_15_54
  next => exact part_0_2_8_15_55
  next => exact part_0_2_8_15_56
  next => exact part_0_2_8_15_57
  next => exact part_0_2_8_15_58

theorem part_0_2_8_17_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,8,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,8,2,0] [37,39,44,45,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_8_17_37
  next => exact part_0_2_8_17_39
  next => exact part_0_2_8_17_44
  next => exact part_0_2_8_17_45
  next => exact part_0_2_8_17_46
  next => exact part_0_2_8_17_48
  next => exact part_0_2_8_17_50
  next => exact part_0_2_8_17_52
  next => exact part_0_2_8_17_53
  next => exact part_0_2_8_17_54
  next => exact part_0_2_8_17_55
  next => exact part_0_2_8_17_56
  next => exact part_0_2_8_17_57
  next => exact part_0_2_8_17_58

theorem part_0_2_8_19_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,8,2,0]=true := by
  decide +kernel

theorem part_0_2_8_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,8,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_8_19_56
