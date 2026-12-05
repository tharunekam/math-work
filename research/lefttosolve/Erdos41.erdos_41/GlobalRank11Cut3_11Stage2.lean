module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_11Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_11_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,11,3,0] [31,35,38,42,45,46,49,50,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_18_31
  next => exact part_0_3_11_18_35
  next => exact part_0_3_11_18_38
  next => exact part_0_3_11_18_42
  next => exact part_0_3_11_18_45
  next => exact part_0_3_11_18_46
  next => exact part_0_3_11_18_49
  next => exact part_0_3_11_18_50
  next => exact part_0_3_11_18_52
  next => exact part_0_3_11_18_53
  next => exact part_0_3_11_18_55
  next => exact part_0_3_11_18_56
  next => exact part_0_3_11_18_57
  next => exact part_0_3_11_18_58

theorem part_0_3_11_20_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,11,3,0] [35,41,44,47,50,52,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_20_35
  next => exact part_0_3_11_20_41
  next => exact part_0_3_11_20_44
  next => exact part_0_3_11_20_47
  next => exact part_0_3_11_20_50
  next => exact part_0_3_11_20_52
  next => exact part_0_3_11_20_53
  next => exact part_0_3_11_20_55
  next => exact part_0_3_11_20_56
  next => exact part_0_3_11_20_58

theorem part_0_3_11_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,11,3,0] [31,39,41,44,47,49,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_24_31
  next => exact part_0_3_11_24_39
  next => exact part_0_3_11_24_41
  next => exact part_0_3_11_24_44
  next => exact part_0_3_11_24_47
  next => exact part_0_3_11_24_49
  next => exact part_0_3_11_24_52
  next => exact part_0_3_11_24_54
  next => exact part_0_3_11_24_55
  next => exact part_0_3_11_24_57

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_11_24
