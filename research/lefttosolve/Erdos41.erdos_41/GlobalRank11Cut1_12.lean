module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_12_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,12,1,0] [46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_15_46
  next => exact part_0_1_12_15_47
  next => exact part_0_1_12_15_48
  next => exact part_0_1_12_15_49
  next => exact part_0_1_12_15_50
  next => exact part_0_1_12_15_51
  next => exact part_0_1_12_15_52
  next => exact part_0_1_12_15_53
  next => exact part_0_1_12_15_54
  next => exact part_0_1_12_15_55
  next => exact part_0_1_12_15_56
  next => exact part_0_1_12_15_57
  next => exact part_0_1_12_15_58

theorem part_0_1_12_16_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,12,1,0] [37,41,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_16_37
  next => exact part_0_1_12_16_41
  next => exact part_0_1_12_16_45
  next => exact part_0_1_12_16_49
  next => exact part_0_1_12_16_50
  next => exact part_0_1_12_16_51
  next => exact part_0_1_12_16_52
  next => exact part_0_1_12_16_53
  next => exact part_0_1_12_16_54
  next => exact part_0_1_12_16_55
  next => exact part_0_1_12_16_56
  next => exact part_0_1_12_16_57
  next => exact part_0_1_12_16_58

theorem part_0_1_12_17_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,12,1,0] [26,31,37,42,43,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_17_26
  next => exact part_0_1_12_17_31
  next => exact part_0_1_12_17_37
  next => exact part_0_1_12_17_42
  next => exact part_0_1_12_17_43
  next => exact part_0_1_12_17_47
  next => exact part_0_1_12_17_48
  next => exact part_0_1_12_17_52
  next => exact part_0_1_12_17_53
  next => exact part_0_1_12_17_54
  next => exact part_0_1_12_17_55
  next => exact part_0_1_12_17_56
  next => exact part_0_1_12_17_57
  next => exact part_0_1_12_17_58

theorem part_0_1_12_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,12,1,0] [26,28,37,38,46,47,48,49,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_21_26
  next => exact part_0_1_12_21_28
  next => exact part_0_1_12_21_37
  next => exact part_0_1_12_21_38
  next => exact part_0_1_12_21_46
  next => exact part_0_1_12_21_47
  next => exact part_0_1_12_21_48
  next => exact part_0_1_12_21_49
  next => exact part_0_1_12_21_55
  next => exact part_0_1_12_21_56
  next => exact part_0_1_12_21_57
  next => exact part_0_1_12_21_58

theorem part_0_1_12_26_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,12,1,0] [30,31,42,43,44,45,46,47,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_26_30
  next => exact part_0_1_12_26_31
  next => exact part_0_1_12_26_42
  next => exact part_0_1_12_26_43
  next => exact part_0_1_12_26_44
  next => exact part_0_1_12_26_45
  next => exact part_0_1_12_26_46
  next => exact part_0_1_12_26_47
  next => exact part_0_1_12_26_55
  next => exact part_0_1_12_26_56
  next => exact part_0_1_12_26_57
  next => exact part_0_1_12_26_58

theorem part_0_1_12_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,12,1,0]=true := by
  decide +kernel

theorem part_0_1_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [12,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [12,1,0] [15,16,17,19,20,21,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_12_15
  next => exact part_0_1_12_16
  next => exact part_0_1_12_17
  next => exact part_0_1_12_19
  next => exact part_0_1_12_20
  next => exact part_0_1_12_21
  next => exact part_0_1_12_26
  next => exact part_0_1_12_27
  next => exact part_0_1_12_28
  next => exact part_0_1_12_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_12
