module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_5_14_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,5,3,0] [29,35,38,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_14_29
  next => exact part_0_3_5_14_35
  next => exact part_0_3_5_14_38
  next => exact part_0_3_5_14_40
  next => exact part_0_3_5_14_41
  next => exact part_0_3_5_14_43
  next => exact part_0_3_5_14_44
  next => exact part_0_3_5_14_45
  next => exact part_0_3_5_14_46
  next => exact part_0_3_5_14_47
  next => exact part_0_3_5_14_48
  next => exact part_0_3_5_14_49
  next => exact part_0_3_5_14_50
  next => exact part_0_3_5_14_51
  next => exact part_0_3_5_14_52
  next => exact part_0_3_5_14_53
  next => exact part_0_3_5_14_54
  next => exact part_0_3_5_14_55
  next => exact part_0_3_5_14_56
  next => exact part_0_3_5_14_57
  next => exact part_0_3_5_14_58

theorem part_0_3_5_16_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,5,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_5_16_51
