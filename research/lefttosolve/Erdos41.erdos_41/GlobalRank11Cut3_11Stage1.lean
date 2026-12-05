module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_11Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_11_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,11,3,0] [38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_13_38
  next => exact part_0_3_11_13_40
  next => exact part_0_3_11_13_41
  next => exact part_0_3_11_13_42
  next => exact part_0_3_11_13_43
  next => exact part_0_3_11_13_44
  next => exact part_0_3_11_13_45
  next => exact part_0_3_11_13_46
  next => exact part_0_3_11_13_47
  next => exact part_0_3_11_13_48
  next => exact part_0_3_11_13_49
  next => exact part_0_3_11_13_50
  next => exact part_0_3_11_13_51
  next => exact part_0_3_11_13_52
  next => exact part_0_3_11_13_53
  next => exact part_0_3_11_13_54
  next => exact part_0_3_11_13_55
  next => exact part_0_3_11_13_56
  next => exact part_0_3_11_13_57
  next => exact part_0_3_11_13_58

theorem part_0_3_11_18_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,11,3,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_11_18_55
