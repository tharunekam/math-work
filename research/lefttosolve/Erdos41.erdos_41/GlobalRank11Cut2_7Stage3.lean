module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_7Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_7_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,2,0] [29,36,38,40,43,45,47,50,52,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_23_29
  next => exact part_0_2_7_23_36
  next => exact part_0_2_7_23_38
  next => exact part_0_2_7_23_40
  next => exact part_0_2_7_23_43
  next => exact part_0_2_7_23_45
  next => exact part_0_2_7_23_47
  next => exact part_0_2_7_23_50
  next => exact part_0_2_7_23_52
  next => exact part_0_2_7_23_54
  next => exact part_0_2_7_23_56
  next => exact part_0_2_7_23_57
  next => exact part_0_2_7_23_58

theorem part_0_2_7_24_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,2,0] [30,32,37,40,42,45,47,49,52,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_24_30
  next => exact part_0_2_7_24_32
  next => exact part_0_2_7_24_37
  next => exact part_0_2_7_24_40
  next => exact part_0_2_7_24_42
  next => exact part_0_2_7_24_45
  next => exact part_0_2_7_24_47
  next => exact part_0_2_7_24_49
  next => exact part_0_2_7_24_52
  next => exact part_0_2_7_24_54
  next => exact part_0_2_7_24_56
  next => exact part_0_2_7_24_57

theorem part_0_2_7_25_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,7,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_7_25_56
