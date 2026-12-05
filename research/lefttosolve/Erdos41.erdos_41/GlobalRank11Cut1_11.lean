module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_11Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_11_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,11,1,0] [28,30,39,40,41,42,43,51,52,53,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_24_28
  next => exact part_0_1_11_24_30
  next => exact part_0_1_11_24_39
  next => exact part_0_1_11_24_40
  next => exact part_0_1_11_24_41
  next => exact part_0_1_11_24_42
  next => exact part_0_1_11_24_43
  next => exact part_0_1_11_24_51
  next => exact part_0_1_11_24_52
  next => exact part_0_1_11_24_53
  next => exact part_0_1_11_24_54
  next => exact part_0_1_11_24_55
  next => exact part_0_1_11_24_56

theorem part_0_1_11_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,1,0] [29,34,43,44,45,49,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_26_29
  next => exact part_0_1_11_26_34
  next => exact part_0_1_11_26_43
  next => exact part_0_1_11_26_44
  next => exact part_0_1_11_26_45
  next => exact part_0_1_11_26_49
  next => exact part_0_1_11_26_54
  next => exact part_0_1_11_26_55
  next => exact part_0_1_11_26_57
  next => exact part_0_1_11_26_58

theorem part_0_1_11_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,11,1,0] [30,34,41,45,46,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_27_30
  next => exact part_0_1_11_27_34
  next => exact part_0_1_11_27_41
  next => exact part_0_1_11_27_45
  next => exact part_0_1_11_27_46
  next => exact part_0_1_11_27_50
  next => exact part_0_1_11_27_51
  next => exact part_0_1_11_27_56
  next => exact part_0_1_11_27_57
  next => exact part_0_1_11_27_58

theorem part_0_1_11_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,11,1,0]=true := by
  decide +kernel

theorem part_0_1_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [11,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [11,1,0] [14,15,17,18,19,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_11_14
  next => exact part_0_1_11_15
  next => exact part_0_1_11_17
  next => exact part_0_1_11_18
  next => exact part_0_1_11_19
  next => exact part_0_1_11_24
  next => exact part_0_1_11_25
  next => exact part_0_1_11_26
  next => exact part_0_1_11_27
  next => exact part_0_1_11_28
  next => exact part_0_1_11_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_11
