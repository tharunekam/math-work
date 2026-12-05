module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_4Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,4,3,0] [29,31,42,45,46,47,48,49,50,51,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_20_29
  next => exact part_0_3_4_20_31
  next => exact part_0_3_4_20_42
  next => exact part_0_3_4_20_45
  next => exact part_0_3_4_20_46
  next => exact part_0_3_4_20_47
  next => exact part_0_3_4_20_48
  next => exact part_0_3_4_20_49
  next => exact part_0_3_4_20_50
  next => exact part_0_3_4_20_51
  next => exact part_0_3_4_20_55
  next => exact part_0_3_4_20_58

theorem part_0_3_4_21_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,4,3,0] [31,32,33,44,47,48,49,50,51,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_21_31
  next => exact part_0_3_4_21_32
  next => exact part_0_3_4_21_33
  next => exact part_0_3_4_21_44
  next => exact part_0_3_4_21_47
  next => exact part_0_3_4_21_48
  next => exact part_0_3_4_21_49
  next => exact part_0_3_4_21_50
  next => exact part_0_3_4_21_51
  next => exact part_0_3_4_21_52
  next => exact part_0_3_4_21_53
  next => exact part_0_3_4_21_54
  next => exact part_0_3_4_21_58

theorem part_0_3_4_22_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,4,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4_22_56
