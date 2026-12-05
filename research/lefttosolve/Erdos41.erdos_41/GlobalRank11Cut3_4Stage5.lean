module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_4Stage4

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,4,3,0] [32,34,35,46,49,50,51,52,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_22_32
  next => exact part_0_3_4_22_34
  next => exact part_0_3_4_22_35
  next => exact part_0_3_4_22_46
  next => exact part_0_3_4_22_49
  next => exact part_0_3_4_22_50
  next => exact part_0_3_4_22_51
  next => exact part_0_3_4_22_52
  next => exact part_0_3_4_22_53
  next => exact part_0_3_4_22_54
  next => exact part_0_3_4_22_55
  next => exact part_0_3_4_22_56
  next => exact part_0_3_4_22_57

theorem part_0_3_4_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,4,3,0] [32,34,35,36,37,48,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_23_32
  next => exact part_0_3_4_23_34
  next => exact part_0_3_4_23_35
  next => exact part_0_3_4_23_36
  next => exact part_0_3_4_23_37
  next => exact part_0_3_4_23_48
  next => exact part_0_3_4_23_51
  next => exact part_0_3_4_23_52
  next => exact part_0_3_4_23_53
  next => exact part_0_3_4_23_54
  next => exact part_0_3_4_23_55
  next => exact part_0_3_4_23_56
  next => exact part_0_3_4_23_57
  next => exact part_0_3_4_23_58

theorem part_0_3_4_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,4,3,0] [33,35,37,38,39,50,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_24_33
  next => exact part_0_3_4_24_35
  next => exact part_0_3_4_24_37
  next => exact part_0_3_4_24_38
  next => exact part_0_3_4_24_39
  next => exact part_0_3_4_24_50
  next => exact part_0_3_4_24_53
  next => exact part_0_3_4_24_54
  next => exact part_0_3_4_24_55
  next => exact part_0_3_4_24_56
  next => exact part_0_3_4_24_57
  next => exact part_0_3_4_24_58

theorem part_0_3_4_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,4,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4_25_38
