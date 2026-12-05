module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_5Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_5_18_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,5,3,0] [32,37,40,42,43,45,47,50,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_18_32
  next => exact part_0_3_5_18_37
  next => exact part_0_3_5_18_40
  next => exact part_0_3_5_18_42
  next => exact part_0_3_5_18_43
  next => exact part_0_3_5_18_45
  next => exact part_0_3_5_18_47
  next => exact part_0_3_5_18_50
  next => exact part_0_3_5_18_52
  next => exact part_0_3_5_18_53
  next => exact part_0_3_5_18_55
  next => exact part_0_3_5_18_56
  next => exact part_0_3_5_18_57
  next => exact part_0_3_5_18_58

theorem part_0_3_5_19_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,5,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,5,3,0] [34,39,42,44,45,46,48,50,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_5_19_34
  next => exact part_0_3_5_19_39
  next => exact part_0_3_5_19_42
  next => exact part_0_3_5_19_44
  next => exact part_0_3_5_19_45
  next => exact part_0_3_5_19_46
  next => exact part_0_3_5_19_48
  next => exact part_0_3_5_19_50
  next => exact part_0_3_5_19_53
  next => exact part_0_3_5_19_55
  next => exact part_0_3_5_19_56
  next => exact part_0_3_5_19_58

theorem part_0_3_5_20_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,5,3,0]=true := by
  decide +kernel

theorem part_0_3_5_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,5,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_5_20_58
