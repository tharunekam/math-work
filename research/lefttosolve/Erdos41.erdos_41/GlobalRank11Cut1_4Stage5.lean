module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage4

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_4_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,4,1,0] [28,39,40,41,42,44,45,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_17_28
  next => exact part_0_1_4_17_39
  next => exact part_0_1_4_17_40
  next => exact part_0_1_4_17_41
  next => exact part_0_1_4_17_42
  next => exact part_0_1_4_17_44
  next => exact part_0_1_4_17_45
  next => exact part_0_1_4_17_48
  next => exact part_0_1_4_17_52
  next => exact part_0_1_4_17_53
  next => exact part_0_1_4_17_54
  next => exact part_0_1_4_17_55
  next => exact part_0_1_4_17_56
  next => exact part_0_1_4_17_57
  next => exact part_0_1_4_17_58

theorem part_0_1_4_18_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,4,1,0] [30,41,42,43,44,45,47,48,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_18_30
  next => exact part_0_1_4_18_41
  next => exact part_0_1_4_18_42
  next => exact part_0_1_4_18_43
  next => exact part_0_1_4_18_44
  next => exact part_0_1_4_18_45
  next => exact part_0_1_4_18_47
  next => exact part_0_1_4_18_48
  next => exact part_0_1_4_18_51
  next => exact part_0_1_4_18_55
  next => exact part_0_1_4_18_56
  next => exact part_0_1_4_18_57
  next => exact part_0_1_4_18_58

theorem part_0_1_4_19_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,4,1,0] [29,32,43,44,45,46,47,48,50,51,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_19_29
  next => exact part_0_1_4_19_32
  next => exact part_0_1_4_19_43
  next => exact part_0_1_4_19_44
  next => exact part_0_1_4_19_45
  next => exact part_0_1_4_19_46
  next => exact part_0_1_4_19_47
  next => exact part_0_1_4_19_48
  next => exact part_0_1_4_19_50
  next => exact part_0_1_4_19_51
  next => exact part_0_1_4_19_54
  next => exact part_0_1_4_19_58

theorem part_0_1_4_20_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,4,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_20_45
