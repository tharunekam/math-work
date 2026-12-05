module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_6Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_6_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,6,1,0] [31,32,36,37,38,42,43,48,49,53,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_23_31
  next => exact part_0_1_6_23_32
  next => exact part_0_1_6_23_36
  next => exact part_0_1_6_23_37
  next => exact part_0_1_6_23_38
  next => exact part_0_1_6_23_42
  next => exact part_0_1_6_23_43
  next => exact part_0_1_6_23_48
  next => exact part_0_1_6_23_49
  next => exact part_0_1_6_23_53
  next => exact part_0_1_6_23_54
  next => exact part_0_1_6_23_55
  next => exact part_0_1_6_23_56
  next => exact part_0_1_6_23_58

theorem part_0_1_6_24_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,6,1,0] [32,38,39,40,44,45,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_24_32
  next => exact part_0_1_6_24_38
  next => exact part_0_1_6_24_39
  next => exact part_0_1_6_24_40
  next => exact part_0_1_6_24_44
  next => exact part_0_1_6_24_45
  next => exact part_0_1_6_24_50
  next => exact part_0_1_6_24_51
  next => exact part_0_1_6_24_55
  next => exact part_0_1_6_24_56
  next => exact part_0_1_6_24_57
  next => exact part_0_1_6_24_58

theorem part_0_1_6_25_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,6,1,0] [33,34,40,41,42,46,47,52,53,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_25_33
  next => exact part_0_1_6_25_34
  next => exact part_0_1_6_25_40
  next => exact part_0_1_6_25_41
  next => exact part_0_1_6_25_42
  next => exact part_0_1_6_25_46
  next => exact part_0_1_6_25_47
  next => exact part_0_1_6_25_52
  next => exact part_0_1_6_25_53
  next => exact part_0_1_6_25_57
  next => exact part_0_1_6_25_58

theorem part_0_1_6_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,6,1,0]=true := by
  decide +kernel

theorem part_0_1_6 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [6,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [6,1,0] [14,15,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_6_14
  next => exact part_0_1_6_15
  next => exact part_0_1_6_19
  next => exact part_0_1_6_20
  next => exact part_0_1_6_21
  next => exact part_0_1_6_22
  next => exact part_0_1_6_23
  next => exact part_0_1_6_24
  next => exact part_0_1_6_25
  next => exact part_0_1_6_26
  next => exact part_0_1_6_27
  next => exact part_0_1_6_28
  next => exact part_0_1_6_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_6
