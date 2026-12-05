module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_8Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_8_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,8,3,0] [32,38,41,44,46,47,49,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_17_32
  next => exact part_0_3_8_17_38
  next => exact part_0_3_8_17_41
  next => exact part_0_3_8_17_44
  next => exact part_0_3_8_17_46
  next => exact part_0_3_8_17_47
  next => exact part_0_3_8_17_49
  next => exact part_0_3_8_17_50
  next => exact part_0_3_8_17_52
  next => exact part_0_3_8_17_53
  next => exact part_0_3_8_17_54
  next => exact part_0_3_8_17_55
  next => exact part_0_3_8_17_56
  next => exact part_0_3_8_17_57
  next => exact part_0_3_8_17_58

theorem part_0_3_8_20_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,8,3,0] [38,39,41,46,47,50,51,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_20_38
  next => exact part_0_3_8_20_39
  next => exact part_0_3_8_20_41
  next => exact part_0_3_8_20_46
  next => exact part_0_3_8_20_47
  next => exact part_0_3_8_20_50
  next => exact part_0_3_8_20_51
  next => exact part_0_3_8_20_53
  next => exact part_0_3_8_20_55
  next => exact part_0_3_8_20_56
  next => exact part_0_3_8_20_58

theorem part_0_3_8_22_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [23,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,8,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_8_22_53
