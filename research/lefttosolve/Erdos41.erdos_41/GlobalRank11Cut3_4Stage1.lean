module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_4Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,4,3,0] [30,33,37,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_14_30
  next => exact part_0_3_4_14_33
  next => exact part_0_3_4_14_37
  next => exact part_0_3_4_14_40
  next => exact part_0_3_4_14_41
  next => exact part_0_3_4_14_43
  next => exact part_0_3_4_14_44
  next => exact part_0_3_4_14_45
  next => exact part_0_3_4_14_46
  next => exact part_0_3_4_14_47
  next => exact part_0_3_4_14_48
  next => exact part_0_3_4_14_49
  next => exact part_0_3_4_14_50
  next => exact part_0_3_4_14_51
  next => exact part_0_3_4_14_52
  next => exact part_0_3_4_14_53
  next => exact part_0_3_4_14_54
  next => exact part_0_3_4_14_55
  next => exact part_0_3_4_14_56
  next => exact part_0_3_4_14_57
  next => exact part_0_3_4_14_58

theorem part_0_3_4_15_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,4,3,0] [32,35,36,40,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_15_32
  next => exact part_0_3_4_15_35
  next => exact part_0_3_4_15_36
  next => exact part_0_3_4_15_40
  next => exact part_0_3_4_15_43
  next => exact part_0_3_4_15_44
  next => exact part_0_3_4_15_46
  next => exact part_0_3_4_15_47
  next => exact part_0_3_4_15_48
  next => exact part_0_3_4_15_49
  next => exact part_0_3_4_15_50
  next => exact part_0_3_4_15_51
  next => exact part_0_3_4_15_52
  next => exact part_0_3_4_15_53
  next => exact part_0_3_4_15_54
  next => exact part_0_3_4_15_55
  next => exact part_0_3_4_15_56
  next => exact part_0_3_4_15_57
  next => exact part_0_3_4_15_58

theorem part_0_3_4_16_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,16,4,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4_16_34
