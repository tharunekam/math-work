module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_7Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_7_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,7,2,0] [37,39,41,44,48,49,50,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_20_37
  next => exact part_0_2_7_20_39
  next => exact part_0_2_7_20_41
  next => exact part_0_2_7_20_44
  next => exact part_0_2_7_20_48
  next => exact part_0_2_7_20_49
  next => exact part_0_2_7_20_50
  next => exact part_0_2_7_20_52
  next => exact part_0_2_7_20_54
  next => exact part_0_2_7_20_55
  next => exact part_0_2_7_20_57

theorem part_0_2_7_22_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,2,0] [28,38,41,43,45,48,50,53,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_22_28
  next => exact part_0_2_7_22_38
  next => exact part_0_2_7_22_41
  next => exact part_0_2_7_22_43
  next => exact part_0_2_7_22_45
  next => exact part_0_2_7_22_48
  next => exact part_0_2_7_22_50
  next => exact part_0_2_7_22_53
  next => exact part_0_2_7_22_54
  next => exact part_0_2_7_22_55
  next => exact part_0_2_7_22_56
  next => exact part_0_2_7_22_58

theorem part_0_2_7_23_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,23,7,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_7_23_47
