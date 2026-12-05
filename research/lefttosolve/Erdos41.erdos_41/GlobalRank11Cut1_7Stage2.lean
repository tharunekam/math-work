module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_7Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_7_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,7,1,0] [33,38,39,44,45,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_18_33
  next => exact part_0_1_7_18_38
  next => exact part_0_1_7_18_39
  next => exact part_0_1_7_18_44
  next => exact part_0_1_7_18_45
  next => exact part_0_1_7_18_48
  next => exact part_0_1_7_18_49
  next => exact part_0_1_7_18_50
  next => exact part_0_1_7_18_51
  next => exact part_0_1_7_18_55
  next => exact part_0_1_7_18_56
  next => exact part_0_1_7_18_57
  next => exact part_0_1_7_18_58

theorem part_0_1_7_22_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,1,0] [26,32,39,40,41,46,47,48,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_22_26
  next => exact part_0_1_7_22_32
  next => exact part_0_1_7_22_39
  next => exact part_0_1_7_22_40
  next => exact part_0_1_7_22_41
  next => exact part_0_1_7_22_46
  next => exact part_0_1_7_22_47
  next => exact part_0_1_7_22_48
  next => exact part_0_1_7_22_53
  next => exact part_0_1_7_22_54
  next => exact part_0_1_7_22_55
  next => exact part_0_1_7_22_56
  next => exact part_0_1_7_22_57

theorem part_0_1_7_23_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,1,0] [27,41,42,43,48,49,50,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_23_27
  next => exact part_0_1_7_23_41
  next => exact part_0_1_7_23_42
  next => exact part_0_1_7_23_43
  next => exact part_0_1_7_23_48
  next => exact part_0_1_7_23_49
  next => exact part_0_1_7_23_50
  next => exact part_0_1_7_23_54
  next => exact part_0_1_7_23_56
  next => exact part_0_1_7_23_57
  next => exact part_0_1_7_23_58

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_7_23
