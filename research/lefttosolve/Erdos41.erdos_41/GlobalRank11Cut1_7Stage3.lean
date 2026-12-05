module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_7Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_7_24_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,1,0] [28,33,39,43,44,45,50,51,52,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_24_28
  next => exact part_0_1_7_24_33
  next => exact part_0_1_7_24_39
  next => exact part_0_1_7_24_43
  next => exact part_0_1_7_24_44
  next => exact part_0_1_7_24_45
  next => exact part_0_1_7_24_50
  next => exact part_0_1_7_24_51
  next => exact part_0_1_7_24_52
  next => exact part_0_1_7_24_56
  next => exact part_0_1_7_24_57

theorem part_0_1_7_25_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,1,0] [29,35,40,41,45,46,47,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_25_29
  next => exact part_0_1_7_25_35
  next => exact part_0_1_7_25_40
  next => exact part_0_1_7_25_41
  next => exact part_0_1_7_25_45
  next => exact part_0_1_7_25_46
  next => exact part_0_1_7_25_47
  next => exact part_0_1_7_25_52
  next => exact part_0_1_7_25_53
  next => exact part_0_1_7_25_54
  next => exact part_0_1_7_25_58

theorem part_0_1_7_26_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,7,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_7_26_48
