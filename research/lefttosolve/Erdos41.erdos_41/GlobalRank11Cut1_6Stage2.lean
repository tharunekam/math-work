module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_6Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_6_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,6,1,0] [29,34,38,39,44,45,49,50,52,53,54,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_21_29
  next => exact part_0_1_6_21_34
  next => exact part_0_1_6_21_38
  next => exact part_0_1_6_21_39
  next => exact part_0_1_6_21_44
  next => exact part_0_1_6_21_45
  next => exact part_0_1_6_21_49
  next => exact part_0_1_6_21_50
  next => exact part_0_1_6_21_52
  next => exact part_0_1_6_21_53
  next => exact part_0_1_6_21_54
  next => exact part_0_1_6_21_55
  next => exact part_0_1_6_21_58

theorem part_0_1_6_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,6,1,0] [31,35,36,40,41,46,47,51,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_22_31
  next => exact part_0_1_6_22_35
  next => exact part_0_1_6_22_36
  next => exact part_0_1_6_22_40
  next => exact part_0_1_6_22_41
  next => exact part_0_1_6_22_46
  next => exact part_0_1_6_22_47
  next => exact part_0_1_6_22_51
  next => exact part_0_1_6_22_52
  next => exact part_0_1_6_22_53
  next => exact part_0_1_6_22_55
  next => exact part_0_1_6_22_56
  next => exact part_0_1_6_22_57
  next => exact part_0_1_6_22_58

theorem part_0_1_6_23_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,6,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_6_23_53
