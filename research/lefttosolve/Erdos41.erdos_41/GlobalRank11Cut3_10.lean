module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_10Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_10_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,10,3,0] [33,37,40,44,47,48,51,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_21_33
  next => exact part_0_3_10_21_37
  next => exact part_0_3_10_21_40
  next => exact part_0_3_10_21_44
  next => exact part_0_3_10_21_47
  next => exact part_0_3_10_21_48
  next => exact part_0_3_10_21_51
  next => exact part_0_3_10_21_54
  next => exact part_0_3_10_21_55
  next => exact part_0_3_10_21_56
  next => exact part_0_3_10_21_58

theorem part_0_3_10_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,10,3,0] [26,34,41,46,48,49,51,52,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_25_26
  next => exact part_0_3_10_25_34
  next => exact part_0_3_10_25_41
  next => exact part_0_3_10_25_46
  next => exact part_0_3_10_25_48
  next => exact part_0_3_10_25_49
  next => exact part_0_3_10_25_51
  next => exact part_0_3_10_25_52
  next => exact part_0_3_10_25_56
  next => exact part_0_3_10_25_58

theorem part_0_3_10_26_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,10,3,0] [28,37,38,41,44,47,48,50,51,53,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_26_28
  next => exact part_0_3_10_26_37
  next => exact part_0_3_10_26_38
  next => exact part_0_3_10_26_41
  next => exact part_0_3_10_26_44
  next => exact part_0_3_10_26_47
  next => exact part_0_3_10_26_48
  next => exact part_0_3_10_26_50
  next => exact part_0_3_10_26_51
  next => exact part_0_3_10_26_53
  next => exact part_0_3_10_26_54
  next => exact part_0_3_10_26_57

theorem part_0_3_10_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [10,3,0] [11,12,18,19,21,22,25,26,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_11
  next => exact part_0_3_10_12
  next => exact part_0_3_10_18
  next => exact part_0_3_10_19
  next => exact part_0_3_10_21
  next => exact part_0_3_10_22
  next => exact part_0_3_10_25
  next => exact part_0_3_10_26
  next => exact part_0_3_10_28
  next => exact part_0_3_10_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_10
