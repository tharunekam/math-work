module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage7

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_4_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,4,1,0] [33,35,37,38,39,42,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_24_33
  next => exact part_0_1_4_24_35
  next => exact part_0_1_4_24_37
  next => exact part_0_1_4_24_38
  next => exact part_0_1_4_24_39
  next => exact part_0_1_4_24_42
  next => exact part_0_1_4_24_53
  next => exact part_0_1_4_24_54
  next => exact part_0_1_4_24_55
  next => exact part_0_1_4_24_56
  next => exact part_0_1_4_24_57
  next => exact part_0_1_4_24_58

theorem part_0_1_4_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,4,1,0] [34,35,36,38,39,40,41,44,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_25_34
  next => exact part_0_1_4_25_35
  next => exact part_0_1_4_25_36
  next => exact part_0_1_4_25_38
  next => exact part_0_1_4_25_39
  next => exact part_0_1_4_25_40
  next => exact part_0_1_4_25_41
  next => exact part_0_1_4_25_44
  next => exact part_0_1_4_25_55
  next => exact part_0_1_4_25_56
  next => exact part_0_1_4_25_57
  next => exact part_0_1_4_25_58

theorem part_0_1_4_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,4,1,0] [35,36,38,40,41,42,43,46,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_26_35
  next => exact part_0_1_4_26_36
  next => exact part_0_1_4_26_38
  next => exact part_0_1_4_26_40
  next => exact part_0_1_4_26_41
  next => exact part_0_1_4_26_42
  next => exact part_0_1_4_26_43
  next => exact part_0_1_4_26_46
  next => exact part_0_1_4_26_57
  next => exact part_0_1_4_26_58

theorem part_0_1_4_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [4,1,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_13
  next => exact part_0_1_4_14
  next => exact part_0_1_4_15
  next => exact part_0_1_4_16
  next => exact part_0_1_4_17
  next => exact part_0_1_4_18
  next => exact part_0_1_4_19
  next => exact part_0_1_4_20
  next => exact part_0_1_4_21
  next => exact part_0_1_4_22
  next => exact part_0_1_4_23
  next => exact part_0_1_4_24
  next => exact part_0_1_4_25
  next => exact part_0_1_4_26
  next => exact part_0_1_4_27
  next => exact part_0_1_4_28
  next => exact part_0_1_4_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4
