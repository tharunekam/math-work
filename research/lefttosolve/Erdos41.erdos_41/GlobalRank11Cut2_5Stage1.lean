module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_5Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,5,2,0] [31,36,39,40,42,45,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_16_31
  next => exact part_0_2_5_16_36
  next => exact part_0_2_5_16_39
  next => exact part_0_2_5_16_40
  next => exact part_0_2_5_16_42
  next => exact part_0_2_5_16_45
  next => exact part_0_2_5_16_47
  next => exact part_0_2_5_16_49
  next => exact part_0_2_5_16_50
  next => exact part_0_2_5_16_51
  next => exact part_0_2_5_16_52
  next => exact part_0_2_5_16_53
  next => exact part_0_2_5_16_54
  next => exact part_0_2_5_16_55
  next => exact part_0_2_5_16_56
  next => exact part_0_2_5_16_57
  next => exact part_0_2_5_16_58

theorem part_0_2_5_17_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,5,2,0] [28,33,38,40,42,43,45,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_17_28
  next => exact part_0_2_5_17_33
  next => exact part_0_2_5_17_38
  next => exact part_0_2_5_17_40
  next => exact part_0_2_5_17_42
  next => exact part_0_2_5_17_43
  next => exact part_0_2_5_17_45
  next => exact part_0_2_5_17_48
  next => exact part_0_2_5_17_50
  next => exact part_0_2_5_17_52
  next => exact part_0_2_5_17_53
  next => exact part_0_2_5_17_54
  next => exact part_0_2_5_17_55
  next => exact part_0_2_5_17_56
  next => exact part_0_2_5_17_57
  next => exact part_0_2_5_17_58

theorem part_0_2_5_18_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,5,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_5_18_51
