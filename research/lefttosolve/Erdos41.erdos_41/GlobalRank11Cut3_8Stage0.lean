module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_8_15_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,8,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,8,3,0] [36,40,41,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_8_15_36
  next => exact part_0_3_8_15_40
  next => exact part_0_3_8_15_41
  next => exact part_0_3_8_15_43
  next => exact part_0_3_8_15_44
  next => exact part_0_3_8_15_46
  next => exact part_0_3_8_15_47
  next => exact part_0_3_8_15_48
  next => exact part_0_3_8_15_49
  next => exact part_0_3_8_15_50
  next => exact part_0_3_8_15_51
  next => exact part_0_3_8_15_52
  next => exact part_0_3_8_15_53
  next => exact part_0_3_8_15_54
  next => exact part_0_3_8_15_55
  next => exact part_0_3_8_15_56
  next => exact part_0_3_8_15_57
  next => exact part_0_3_8_15_58

theorem part_0_3_8_17_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,8,3,0]=true := by
  decide +kernel

theorem part_0_3_8_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,8,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_8_17_52
