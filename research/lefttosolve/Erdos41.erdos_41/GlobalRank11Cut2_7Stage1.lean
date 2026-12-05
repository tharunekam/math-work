module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_7Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_7_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,7,2,0] [34,39,40,42,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_15_34
  next => exact part_0_2_7_15_39
  next => exact part_0_2_7_15_40
  next => exact part_0_2_7_15_42
  next => exact part_0_2_7_15_44
  next => exact part_0_2_7_15_46
  next => exact part_0_2_7_15_47
  next => exact part_0_2_7_15_48
  next => exact part_0_2_7_15_49
  next => exact part_0_2_7_15_50
  next => exact part_0_2_7_15_51
  next => exact part_0_2_7_15_52
  next => exact part_0_2_7_15_53
  next => exact part_0_2_7_15_54
  next => exact part_0_2_7_15_55
  next => exact part_0_2_7_15_56
  next => exact part_0_2_7_15_57
  next => exact part_0_2_7_15_58

theorem part_0_2_7_18_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,7,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,7,2,0] [33,35,37,42,44,46,48,49,51,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_7_18_33
  next => exact part_0_2_7_18_35
  next => exact part_0_2_7_18_37
  next => exact part_0_2_7_18_42
  next => exact part_0_2_7_18_44
  next => exact part_0_2_7_18_46
  next => exact part_0_2_7_18_48
  next => exact part_0_2_7_18_49
  next => exact part_0_2_7_18_51
  next => exact part_0_2_7_18_53
  next => exact part_0_2_7_18_55
  next => exact part_0_2_7_18_56
  next => exact part_0_2_7_18_57
  next => exact part_0_2_7_18_58

theorem part_0_2_7_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,7,2,0]=true := by
  decide +kernel

theorem part_0_2_7_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,7,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_7_20_39
