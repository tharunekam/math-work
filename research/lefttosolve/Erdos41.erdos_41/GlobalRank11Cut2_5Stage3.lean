module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_5Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,5,2,0] [30,33,36,41,46,48,49,50,51,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_21_30
  next => exact part_0_2_5_21_33
  next => exact part_0_2_5_21_36
  next => exact part_0_2_5_21_41
  next => exact part_0_2_5_21_46
  next => exact part_0_2_5_21_48
  next => exact part_0_2_5_21_49
  next => exact part_0_2_5_21_50
  next => exact part_0_2_5_21_51
  next => exact part_0_2_5_21_52
  next => exact part_0_2_5_21_54
  next => exact part_0_2_5_21_55
  next => exact part_0_2_5_21_57

theorem part_0_2_5_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,5,2,0] [31,35,38,43,48,50,51,52,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_22_31
  next => exact part_0_2_5_22_35
  next => exact part_0_2_5_22_38
  next => exact part_0_2_5_22_43
  next => exact part_0_2_5_22_48
  next => exact part_0_2_5_22_50
  next => exact part_0_2_5_22_51
  next => exact part_0_2_5_22_52
  next => exact part_0_2_5_22_53
  next => exact part_0_2_5_22_54
  next => exact part_0_2_5_22_55
  next => exact part_0_2_5_22_57
  next => exact part_0_2_5_22_58

theorem part_0_2_5_23_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,5,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_5_23_52
