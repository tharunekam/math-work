module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_7Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_7_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,7,1,0] [27,35,36,42,43,44,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_16_27
  next => exact part_0_1_7_16_35
  next => exact part_0_1_7_16_36
  next => exact part_0_1_7_16_42
  next => exact part_0_1_7_16_43
  next => exact part_0_1_7_16_44
  next => exact part_0_1_7_16_45
  next => exact part_0_1_7_16_49
  next => exact part_0_1_7_16_50
  next => exact part_0_1_7_16_51
  next => exact part_0_1_7_16_52
  next => exact part_0_1_7_16_53
  next => exact part_0_1_7_16_54
  next => exact part_0_1_7_16_55
  next => exact part_0_1_7_16_56
  next => exact part_0_1_7_16_57
  next => exact part_0_1_7_16_58

theorem part_0_1_7_17_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,7,1,0] [36,38,42,45,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_17_36
  next => exact part_0_1_7_17_38
  next => exact part_0_1_7_17_42
  next => exact part_0_1_7_17_45
  next => exact part_0_1_7_17_46
  next => exact part_0_1_7_17_47
  next => exact part_0_1_7_17_48
  next => exact part_0_1_7_17_52
  next => exact part_0_1_7_17_53
  next => exact part_0_1_7_17_54
  next => exact part_0_1_7_17_55
  next => exact part_0_1_7_17_56
  next => exact part_0_1_7_17_57
  next => exact part_0_1_7_17_58

theorem part_0_1_7_18_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,7,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_7_18_48
