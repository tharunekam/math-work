module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_10Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_10_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,10,1,0] [35,39,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_14_35
  next => exact part_0_1_10_14_39
  next => exact part_0_1_10_14_43
  next => exact part_0_1_10_14_44
  next => exact part_0_1_10_14_45
  next => exact part_0_1_10_14_46
  next => exact part_0_1_10_14_47
  next => exact part_0_1_10_14_48
  next => exact part_0_1_10_14_49
  next => exact part_0_1_10_14_50
  next => exact part_0_1_10_14_51
  next => exact part_0_1_10_14_52
  next => exact part_0_1_10_14_53
  next => exact part_0_1_10_14_54
  next => exact part_0_1_10_14_55
  next => exact part_0_1_10_14_56
  next => exact part_0_1_10_14_57
  next => exact part_0_1_10_14_58

theorem part_0_1_10_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,10,1,0] [39,43,44,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_16_39
  next => exact part_0_1_10_16_43
  next => exact part_0_1_10_16_44
  next => exact part_0_1_10_16_45
  next => exact part_0_1_10_16_49
  next => exact part_0_1_10_16_50
  next => exact part_0_1_10_16_51
  next => exact part_0_1_10_16_52
  next => exact part_0_1_10_16_53
  next => exact part_0_1_10_16_54
  next => exact part_0_1_10_16_55
  next => exact part_0_1_10_16_56
  next => exact part_0_1_10_16_57
  next => exact part_0_1_10_16_58

theorem part_0_1_10_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,10,1,0] [38,39,45,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_17_38
  next => exact part_0_1_10_17_39
  next => exact part_0_1_10_17_45
  next => exact part_0_1_10_17_46
  next => exact part_0_1_10_17_47
  next => exact part_0_1_10_17_48
  next => exact part_0_1_10_17_52
  next => exact part_0_1_10_17_53
  next => exact part_0_1_10_17_54
  next => exact part_0_1_10_17_55
  next => exact part_0_1_10_17_56
  next => exact part_0_1_10_17_57
  next => exact part_0_1_10_17_58

theorem part_0_1_10_22_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,10,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_10_22_36
