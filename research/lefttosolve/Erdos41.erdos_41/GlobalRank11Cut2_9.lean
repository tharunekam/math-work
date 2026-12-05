module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_9Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_9_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,9,2,0] [32,41,42,44,49,50,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_19_32
  next => exact part_0_2_9_19_41
  next => exact part_0_2_9_19_42
  next => exact part_0_2_9_19_44
  next => exact part_0_2_9_19_49
  next => exact part_0_2_9_19_50
  next => exact part_0_2_9_19_51
  next => exact part_0_2_9_19_52
  next => exact part_0_2_9_19_54
  next => exact part_0_2_9_19_56
  next => exact part_0_2_9_19_58

theorem part_0_2_9_21_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,9,2,0] [29,34,36,41,43,46,48,50,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_21_29
  next => exact part_0_2_9_21_34
  next => exact part_0_2_9_21_36
  next => exact part_0_2_9_21_41
  next => exact part_0_2_9_21_43
  next => exact part_0_2_9_21_46
  next => exact part_0_2_9_21_48
  next => exact part_0_2_9_21_50
  next => exact part_0_2_9_21_53
  next => exact part_0_2_9_21_55
  next => exact part_0_2_9_21_56
  next => exact part_0_2_9_21_57
  next => exact part_0_2_9_21_58

theorem part_0_2_9_22_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,9,2,0] [30,34,39,41,43,45,47,50,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_22_30
  next => exact part_0_2_9_22_34
  next => exact part_0_2_9_22_39
  next => exact part_0_2_9_22_41
  next => exact part_0_2_9_22_43
  next => exact part_0_2_9_22_45
  next => exact part_0_2_9_22_47
  next => exact part_0_2_9_22_50
  next => exact part_0_2_9_22_52
  next => exact part_0_2_9_22_54
  next => exact part_0_2_9_22_56
  next => exact part_0_2_9_22_58

theorem part_0_2_9_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,9,2,0]=true := by
  decide +kernel

theorem part_0_2_9 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [9,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [9,2,0] [12,15,17,19,21,22,24,26,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_9_12
  next => exact part_0_2_9_15
  next => exact part_0_2_9_17
  next => exact part_0_2_9_19
  next => exact part_0_2_9_21
  next => exact part_0_2_9_22
  next => exact part_0_2_9_24
  next => exact part_0_2_9_26
  next => exact part_0_2_9_28
  next => exact part_0_2_9_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_9
