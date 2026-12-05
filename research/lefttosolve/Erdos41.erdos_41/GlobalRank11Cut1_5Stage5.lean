module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_5Stage4

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,5,1,0] [29,36,37,41,46,50,51,52,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_22_29
  next => exact part_0_1_5_22_36
  next => exact part_0_1_5_22_37
  next => exact part_0_1_5_22_41
  next => exact part_0_1_5_22_46
  next => exact part_0_1_5_22_50
  next => exact part_0_1_5_22_51
  next => exact part_0_1_5_22_52
  next => exact part_0_1_5_22_53
  next => exact part_0_1_5_22_54
  next => exact part_0_1_5_22_55
  next => exact part_0_1_5_22_57
  next => exact part_0_1_5_22_58

theorem part_0_1_5_23_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,5,1,0] [30,35,38,39,43,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_23_30
  next => exact part_0_1_5_23_35
  next => exact part_0_1_5_23_38
  next => exact part_0_1_5_23_39
  next => exact part_0_1_5_23_43
  next => exact part_0_1_5_23_48
  next => exact part_0_1_5_23_52
  next => exact part_0_1_5_23_53
  next => exact part_0_1_5_23_54
  next => exact part_0_1_5_23_55
  next => exact part_0_1_5_23_56
  next => exact part_0_1_5_23_57
  next => exact part_0_1_5_23_58

theorem part_0_1_5_24_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,5,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5_24_55
