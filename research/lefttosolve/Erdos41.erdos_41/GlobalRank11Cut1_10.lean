module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_10_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,10,1,0] [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_13_40
  next => exact part_0_1_10_13_41
  next => exact part_0_1_10_13_42
  next => exact part_0_1_10_13_43
  next => exact part_0_1_10_13_44
  next => exact part_0_1_10_13_45
  next => exact part_0_1_10_13_46
  next => exact part_0_1_10_13_47
  next => exact part_0_1_10_13_48
  next => exact part_0_1_10_13_49
  next => exact part_0_1_10_13_50
  next => exact part_0_1_10_13_51
  next => exact part_0_1_10_13_52
  next => exact part_0_1_10_13_53
  next => exact part_0_1_10_13_54
  next => exact part_0_1_10_13_55
  next => exact part_0_1_10_13_56
  next => exact part_0_1_10_13_57
  next => exact part_0_1_10_13_58

theorem part_0_1_10_14_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,10,1,0] [35,39,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_14_35
  next => exact part_0_1_10_14_39
  next => exact part_0_1_10_14_43
  next => exact part_0_1_10_14_44
  next => exact part_0_1_10_14_45
  next => exact part_0_1_10_14_46
  next => exact part_0_1_10_14_47
  next => exact part_0_1_10_14_48
  next => exact part_0_1_10_14_49
  next => exact part_0_1_10_14_50
  next => exact part_0_1_10_14_51
  next => exact part_0_1_10_14_52
  next => exact part_0_1_10_14_53
  next => exact part_0_1_10_14_54
  next => exact part_0_1_10_14_55
  next => exact part_0_1_10_14_56
  next => exact part_0_1_10_14_57
  next => exact part_0_1_10_14_58

theorem part_0_1_10_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,10,1,0] [39,43,44,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_16_39
  next => exact part_0_1_10_16_43
  next => exact part_0_1_10_16_44
  next => exact part_0_1_10_16_45
  next => exact part_0_1_10_16_49
  next => exact part_0_1_10_16_50
  next => exact part_0_1_10_16_51
  next => exact part_0_1_10_16_52
  next => exact part_0_1_10_16_53
  next => exact part_0_1_10_16_54
  next => exact part_0_1_10_16_55
  next => exact part_0_1_10_16_56
  next => exact part_0_1_10_16_57
  next => exact part_0_1_10_16_58

theorem part_0_1_10_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,10,1,0] [38,39,45,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_17_38
  next => exact part_0_1_10_17_39
  next => exact part_0_1_10_17_45
  next => exact part_0_1_10_17_46
  next => exact part_0_1_10_17_47
  next => exact part_0_1_10_17_48
  next => exact part_0_1_10_17_52
  next => exact part_0_1_10_17_53
  next => exact part_0_1_10_17_54
  next => exact part_0_1_10_17_55
  next => exact part_0_1_10_17_56
  next => exact part_0_1_10_17_57
  next => exact part_0_1_10_17_58

theorem part_0_1_10_22_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,10,1,0] [26,36,37,38,39,47,48,49,50,51,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_22_26
  next => exact part_0_1_10_22_36
  next => exact part_0_1_10_22_37
  next => exact part_0_1_10_22_38
  next => exact part_0_1_10_22_39
  next => exact part_0_1_10_22_47
  next => exact part_0_1_10_22_48
  next => exact part_0_1_10_22_49
  next => exact part_0_1_10_22_50
  next => exact part_0_1_10_22_51
  next => exact part_0_1_10_22_57
  next => exact part_0_1_10_22_58

theorem part_0_1_10_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,10,1,0] [27,40,41,45,50,51,53,54,55] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_24_27
  next => exact part_0_1_10_24_40
  next => exact part_0_1_10_24_41
  next => exact part_0_1_10_24_45
  next => exact part_0_1_10_24_50
  next => exact part_0_1_10_24_51
  next => exact part_0_1_10_24_53
  next => exact part_0_1_10_24_54
  next => exact part_0_1_10_24_55

theorem part_0_1_10_25_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,10,1,0] [32,38,42,46,47,52,53,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_25_32
  next => exact part_0_1_10_25_38
  next => exact part_0_1_10_25_42
  next => exact part_0_1_10_25_46
  next => exact part_0_1_10_25_47
  next => exact part_0_1_10_25_52
  next => exact part_0_1_10_25_53
  next => exact part_0_1_10_25_54
  next => exact part_0_1_10_25_56
  next => exact part_0_1_10_25_57

theorem part_0_1_10_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,10,1,0]=true := by
  decide +kernel

theorem part_0_1_10 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [10,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [10,1,0] [13,14,16,17,22,23,24,25,26,27] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_10_13
  next => exact part_0_1_10_14
  next => exact part_0_1_10_16
  next => exact part_0_1_10_17
  next => exact part_0_1_10_22
  next => exact part_0_1_10_23
  next => exact part_0_1_10_24
  next => exact part_0_1_10_25
  next => exact part_0_1_10_26
  next => exact part_0_1_10_27

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_10
