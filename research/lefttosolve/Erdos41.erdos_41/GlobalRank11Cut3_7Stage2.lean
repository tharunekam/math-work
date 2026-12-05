module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_7Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_7_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,7,3,0] [25,32,35,38,39,42,45,48,49,51,52,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_20_25
  next => exact part_0_3_7_20_32
  next => exact part_0_3_7_20_35
  next => exact part_0_3_7_20_38
  next => exact part_0_3_7_20_39
  next => exact part_0_3_7_20_42
  next => exact part_0_3_7_20_45
  next => exact part_0_3_7_20_48
  next => exact part_0_3_7_20_49
  next => exact part_0_3_7_20_51
  next => exact part_0_3_7_20_52
  next => exact part_0_3_7_20_55
  next => exact part_0_3_7_20_56
  next => exact part_0_3_7_20_58

theorem part_0_3_7_22_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,3,0] [27,31,35,39,42,43,46,49,50,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_22_27
  next => exact part_0_3_7_22_31
  next => exact part_0_3_7_22_35
  next => exact part_0_3_7_22_39
  next => exact part_0_3_7_22_42
  next => exact part_0_3_7_22_43
  next => exact part_0_3_7_22_46
  next => exact part_0_3_7_22_49
  next => exact part_0_3_7_22_50
  next => exact part_0_3_7_22_53
  next => exact part_0_3_7_22_54
  next => exact part_0_3_7_22_55
  next => exact part_0_3_7_22_57
  next => exact part_0_3_7_22_58

theorem part_0_3_7_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_7_23_57
