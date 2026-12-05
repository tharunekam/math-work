module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_11Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_11_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,11,2,0] [42,43,48,50,51,52,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_19_42
  next => exact part_0_2_11_19_43
  next => exact part_0_2_11_19_48
  next => exact part_0_2_11_19_50
  next => exact part_0_2_11_19_51
  next => exact part_0_2_11_19_52
  next => exact part_0_2_11_19_54
  next => exact part_0_2_11_19_56
  next => exact part_0_2_11_19_58

theorem part_0_2_11_21_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,11,2,0] [27,35,36,37,45,46,47,48,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_21_27
  next => exact part_0_2_11_21_35
  next => exact part_0_2_11_21_36
  next => exact part_0_2_11_21_37
  next => exact part_0_2_11_21_45
  next => exact part_0_2_11_21_46
  next => exact part_0_2_11_21_47
  next => exact part_0_2_11_21_48
  next => exact part_0_2_11_21_54
  next => exact part_0_2_11_21_55
  next => exact part_0_2_11_21_56
  next => exact part_0_2_11_21_57
  next => exact part_0_2_11_21_58

theorem part_0_2_11_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,11,2,0] [28,38,39,40,49,50,51,52,54] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_23_28
  next => exact part_0_2_11_23_38
  next => exact part_0_2_11_23_39
  next => exact part_0_2_11_23_40
  next => exact part_0_2_11_23_49
  next => exact part_0_2_11_23_50
  next => exact part_0_2_11_23_51
  next => exact part_0_2_11_23_52
  next => exact part_0_2_11_23_54

theorem part_0_2_11_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,11,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_11_25
