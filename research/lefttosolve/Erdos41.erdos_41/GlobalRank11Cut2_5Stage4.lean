module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_5Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,5,2,0] [34,35,37,40,45,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_23_34
  next => exact part_0_2_5_23_35
  next => exact part_0_2_5_23_37
  next => exact part_0_2_5_23_40
  next => exact part_0_2_5_23_45
  next => exact part_0_2_5_23_50
  next => exact part_0_2_5_23_52
  next => exact part_0_2_5_23_53
  next => exact part_0_2_5_23_54
  next => exact part_0_2_5_23_55
  next => exact part_0_2_5_23_56
  next => exact part_0_2_5_23_57
  next => exact part_0_2_5_23_58

theorem part_0_2_5_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,5,2,0] [33,37,39,42,47,52,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_24_33
  next => exact part_0_2_5_24_37
  next => exact part_0_2_5_24_39
  next => exact part_0_2_5_24_42
  next => exact part_0_2_5_24_47
  next => exact part_0_2_5_24_52
  next => exact part_0_2_5_24_54
  next => exact part_0_2_5_24_55
  next => exact part_0_2_5_24_56
  next => exact part_0_2_5_24_57
  next => exact part_0_2_5_24_58

theorem part_0_2_5_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,5,2,0] [34,36,37,38,39,41,44,49,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_25_34
  next => exact part_0_2_5_25_36
  next => exact part_0_2_5_25_37
  next => exact part_0_2_5_25_38
  next => exact part_0_2_5_25_39
  next => exact part_0_2_5_25_41
  next => exact part_0_2_5_25_44
  next => exact part_0_2_5_25_49
  next => exact part_0_2_5_25_54
  next => exact part_0_2_5_25_56
  next => exact part_0_2_5_25_57
  next => exact part_0_2_5_25_58

theorem part_0_2_5_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,5,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_5_26_35
