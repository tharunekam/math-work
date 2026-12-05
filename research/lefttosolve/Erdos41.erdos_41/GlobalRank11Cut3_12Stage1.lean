module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_12Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_12_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,12,3,0] [41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_14_41
  next => exact part_0_3_12_14_43
  next => exact part_0_3_12_14_44
  next => exact part_0_3_12_14_45
  next => exact part_0_3_12_14_46
  next => exact part_0_3_12_14_47
  next => exact part_0_3_12_14_48
  next => exact part_0_3_12_14_49
  next => exact part_0_3_12_14_50
  next => exact part_0_3_12_14_51
  next => exact part_0_3_12_14_52
  next => exact part_0_3_12_14_53
  next => exact part_0_3_12_14_54
  next => exact part_0_3_12_14_55
  next => exact part_0_3_12_14_56
  next => exact part_0_3_12_14_57
  next => exact part_0_3_12_14_58

theorem part_0_3_12_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,12,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,12,3,0] [39,43,46,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_12_16_39
  next => exact part_0_3_12_16_43
  next => exact part_0_3_12_16_46
  next => exact part_0_3_12_16_47
  next => exact part_0_3_12_16_49
  next => exact part_0_3_12_16_50
  next => exact part_0_3_12_16_51
  next => exact part_0_3_12_16_52
  next => exact part_0_3_12_16_53
  next => exact part_0_3_12_16_54
  next => exact part_0_3_12_16_55
  next => exact part_0_3_12_16_56
  next => exact part_0_3_12_16_57
  next => exact part_0_3_12_16_58

theorem part_0_3_12_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,12,3,0]=true := by
  decide +kernel

theorem part_0_3_12_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,12,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_12_17_54
