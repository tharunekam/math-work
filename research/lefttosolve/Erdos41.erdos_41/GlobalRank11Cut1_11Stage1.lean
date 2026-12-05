module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_11Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_11_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,11,1,0] [30,36,41,42,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_17_30
  next => exact part_0_1_11_17_36
  next => exact part_0_1_11_17_41
  next => exact part_0_1_11_17_42
  next => exact part_0_1_11_17_46
  next => exact part_0_1_11_17_47
  next => exact part_0_1_11_17_48
  next => exact part_0_1_11_17_52
  next => exact part_0_1_11_17_53
  next => exact part_0_1_11_17_54
  next => exact part_0_1_11_17_55
  next => exact part_0_1_11_17_56
  next => exact part_0_1_11_17_57
  next => exact part_0_1_11_17_58

theorem part_0_1_11_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,11,1,0] [41,44,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_18_41
  next => exact part_0_1_11_18_44
  next => exact part_0_1_11_18_48
  next => exact part_0_1_11_18_49
  next => exact part_0_1_11_18_50
  next => exact part_0_1_11_18_51
  next => exact part_0_1_11_18_55
  next => exact part_0_1_11_18_56
  next => exact part_0_1_11_18_57
  next => exact part_0_1_11_18_58

theorem part_0_1_11_19_25_65 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [65,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_66 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [66,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_70 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [70,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_71 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [71,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_72 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [72,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_76 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [76,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_77 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [77,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_78 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [78,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_79 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [79,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_80 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [80,25,19,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_19_25_81 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 5 6 [81,25,19,11,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11_19_25_81
