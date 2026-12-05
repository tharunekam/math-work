module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_11Stage2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_11_26_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,11,3,0] [28,35,36,43,47,50,51,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_26_28
  next => exact part_0_3_11_26_35
  next => exact part_0_3_11_26_36
  next => exact part_0_3_11_26_43
  next => exact part_0_3_11_26_47
  next => exact part_0_3_11_26_50
  next => exact part_0_3_11_26_51
  next => exact part_0_3_11_26_53
  next => exact part_0_3_11_26_54
  next => exact part_0_3_11_26_58

theorem part_0_3_11_28_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,28,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [28,11,3,0] [29,35,38,40,41,43,46,49,51,52,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_28_29
  next => exact part_0_3_11_28_35
  next => exact part_0_3_11_28_38
  next => exact part_0_3_11_28_40
  next => exact part_0_3_11_28_41
  next => exact part_0_3_11_28_43
  next => exact part_0_3_11_28_46
  next => exact part_0_3_11_28_49
  next => exact part_0_3_11_28_51
  next => exact part_0_3_11_28_52
  next => exact part_0_3_11_28_54
  next => exact part_0_3_11_28_55
  next => exact part_0_3_11_28_57
  next => exact part_0_3_11_28_58

theorem part_0_3_11_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [11,3,0] [12,13,18,20,21,23,24,26,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_12
  next => exact part_0_3_11_13
  next => exact part_0_3_11_18
  next => exact part_0_3_11_20
  next => exact part_0_3_11_21
  next => exact part_0_3_11_23
  next => exact part_0_3_11_24
  next => exact part_0_3_11_26
  next => exact part_0_3_11_28
  next => exact part_0_3_11_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_11
