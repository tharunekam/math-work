module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_4_13_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,4,3,0] [28,34,37,38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_13_28
  next => exact part_0_3_4_13_34
  next => exact part_0_3_4_13_37
  next => exact part_0_3_4_13_38
  next => exact part_0_3_4_13_40
  next => exact part_0_3_4_13_41
  next => exact part_0_3_4_13_42
  next => exact part_0_3_4_13_43
  next => exact part_0_3_4_13_44
  next => exact part_0_3_4_13_45
  next => exact part_0_3_4_13_46
  next => exact part_0_3_4_13_47
  next => exact part_0_3_4_13_48
  next => exact part_0_3_4_13_49
  next => exact part_0_3_4_13_50
  next => exact part_0_3_4_13_51
  next => exact part_0_3_4_13_52
  next => exact part_0_3_4_13_53
  next => exact part_0_3_4_13_54
  next => exact part_0_3_4_13_55
  next => exact part_0_3_4_13_56
  next => exact part_0_3_4_13_57
  next => exact part_0_3_4_13_58

theorem part_0_3_4_14_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,4,3,0] [30,33,37,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_14_30
  next => exact part_0_3_4_14_33
  next => exact part_0_3_4_14_37
  next => exact part_0_3_4_14_40
  next => exact part_0_3_4_14_41
  next => exact part_0_3_4_14_43
  next => exact part_0_3_4_14_44
  next => exact part_0_3_4_14_45
  next => exact part_0_3_4_14_46
  next => exact part_0_3_4_14_47
  next => exact part_0_3_4_14_48
  next => exact part_0_3_4_14_49
  next => exact part_0_3_4_14_50
  next => exact part_0_3_4_14_51
  next => exact part_0_3_4_14_52
  next => exact part_0_3_4_14_53
  next => exact part_0_3_4_14_54
  next => exact part_0_3_4_14_55
  next => exact part_0_3_4_14_56
  next => exact part_0_3_4_14_57
  next => exact part_0_3_4_14_58

theorem part_0_3_4_15_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,15,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_15 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [15,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [15,4,3,0] [32,35,36,40,43,44,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_15_32
  next => exact part_0_3_4_15_35
  next => exact part_0_3_4_15_36
  next => exact part_0_3_4_15_40
  next => exact part_0_3_4_15_43
  next => exact part_0_3_4_15_44
  next => exact part_0_3_4_15_46
  next => exact part_0_3_4_15_47
  next => exact part_0_3_4_15_48
  next => exact part_0_3_4_15_49
  next => exact part_0_3_4_15_50
  next => exact part_0_3_4_15_51
  next => exact part_0_3_4_15_52
  next => exact part_0_3_4_15_53
  next => exact part_0_3_4_15_54
  next => exact part_0_3_4_15_55
  next => exact part_0_3_4_15_56
  next => exact part_0_3_4_15_57
  next => exact part_0_3_4_15_58

theorem part_0_3_4_16_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,4,3,0] [34,37,38,39,43,46,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_16_34
  next => exact part_0_3_4_16_37
  next => exact part_0_3_4_16_38
  next => exact part_0_3_4_16_39
  next => exact part_0_3_4_16_43
  next => exact part_0_3_4_16_46
  next => exact part_0_3_4_16_47
  next => exact part_0_3_4_16_49
  next => exact part_0_3_4_16_50
  next => exact part_0_3_4_16_51
  next => exact part_0_3_4_16_52
  next => exact part_0_3_4_16_53
  next => exact part_0_3_4_16_54
  next => exact part_0_3_4_16_55
  next => exact part_0_3_4_16_56
  next => exact part_0_3_4_16_57
  next => exact part_0_3_4_16_58

theorem part_0_3_4_17_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,4,3,0] [36,39,40,41,42,46,49,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_17_36
  next => exact part_0_3_4_17_39
  next => exact part_0_3_4_17_40
  next => exact part_0_3_4_17_41
  next => exact part_0_3_4_17_42
  next => exact part_0_3_4_17_46
  next => exact part_0_3_4_17_49
  next => exact part_0_3_4_17_50
  next => exact part_0_3_4_17_52
  next => exact part_0_3_4_17_53
  next => exact part_0_3_4_17_54
  next => exact part_0_3_4_17_55
  next => exact part_0_3_4_17_56
  next => exact part_0_3_4_17_57
  next => exact part_0_3_4_17_58

theorem part_0_3_4_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,4,3,0] [38,41,42,43,44,45,49,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_18_38
  next => exact part_0_3_4_18_41
  next => exact part_0_3_4_18_42
  next => exact part_0_3_4_18_43
  next => exact part_0_3_4_18_44
  next => exact part_0_3_4_18_45
  next => exact part_0_3_4_18_49
  next => exact part_0_3_4_18_52
  next => exact part_0_3_4_18_53
  next => exact part_0_3_4_18_55
  next => exact part_0_3_4_18_56
  next => exact part_0_3_4_18_57
  next => exact part_0_3_4_18_58

theorem part_0_3_4_19_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,4,3,0] [28,29,40,43,44,45,46,47,48,52,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_19_28
  next => exact part_0_3_4_19_29
  next => exact part_0_3_4_19_40
  next => exact part_0_3_4_19_43
  next => exact part_0_3_4_19_44
  next => exact part_0_3_4_19_45
  next => exact part_0_3_4_19_46
  next => exact part_0_3_4_19_47
  next => exact part_0_3_4_19_48
  next => exact part_0_3_4_19_52
  next => exact part_0_3_4_19_55
  next => exact part_0_3_4_19_56
  next => exact part_0_3_4_19_58

theorem part_0_3_4_20_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,4,3,0] [29,31,42,45,46,47,48,49,50,51,55,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_20_29
  next => exact part_0_3_4_20_31
  next => exact part_0_3_4_20_42
  next => exact part_0_3_4_20_45
  next => exact part_0_3_4_20_46
  next => exact part_0_3_4_20_47
  next => exact part_0_3_4_20_48
  next => exact part_0_3_4_20_49
  next => exact part_0_3_4_20_50
  next => exact part_0_3_4_20_51
  next => exact part_0_3_4_20_55
  next => exact part_0_3_4_20_58

theorem part_0_3_4_21_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,4,3,0] [31,32,33,44,47,48,49,50,51,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_21_31
  next => exact part_0_3_4_21_32
  next => exact part_0_3_4_21_33
  next => exact part_0_3_4_21_44
  next => exact part_0_3_4_21_47
  next => exact part_0_3_4_21_48
  next => exact part_0_3_4_21_49
  next => exact part_0_3_4_21_50
  next => exact part_0_3_4_21_51
  next => exact part_0_3_4_21_52
  next => exact part_0_3_4_21_53
  next => exact part_0_3_4_21_54
  next => exact part_0_3_4_21_58

theorem part_0_3_4_22_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,4,3,0] [32,34,35,46,49,50,51,52,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_22_32
  next => exact part_0_3_4_22_34
  next => exact part_0_3_4_22_35
  next => exact part_0_3_4_22_46
  next => exact part_0_3_4_22_49
  next => exact part_0_3_4_22_50
  next => exact part_0_3_4_22_51
  next => exact part_0_3_4_22_52
  next => exact part_0_3_4_22_53
  next => exact part_0_3_4_22_54
  next => exact part_0_3_4_22_55
  next => exact part_0_3_4_22_56
  next => exact part_0_3_4_22_57

theorem part_0_3_4_23_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,4,3,0] [32,34,35,36,37,48,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_23_32
  next => exact part_0_3_4_23_34
  next => exact part_0_3_4_23_35
  next => exact part_0_3_4_23_36
  next => exact part_0_3_4_23_37
  next => exact part_0_3_4_23_48
  next => exact part_0_3_4_23_51
  next => exact part_0_3_4_23_52
  next => exact part_0_3_4_23_53
  next => exact part_0_3_4_23_54
  next => exact part_0_3_4_23_55
  next => exact part_0_3_4_23_56
  next => exact part_0_3_4_23_57
  next => exact part_0_3_4_23_58

theorem part_0_3_4_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,4,3,0] [33,35,37,38,39,50,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_24_33
  next => exact part_0_3_4_24_35
  next => exact part_0_3_4_24_37
  next => exact part_0_3_4_24_38
  next => exact part_0_3_4_24_39
  next => exact part_0_3_4_24_50
  next => exact part_0_3_4_24_53
  next => exact part_0_3_4_24_54
  next => exact part_0_3_4_24_55
  next => exact part_0_3_4_24_56
  next => exact part_0_3_4_24_57
  next => exact part_0_3_4_24_58

theorem part_0_3_4_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,4,3,0] [34,35,37,38,39,40,41,52,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_25_34
  next => exact part_0_3_4_25_35
  next => exact part_0_3_4_25_37
  next => exact part_0_3_4_25_38
  next => exact part_0_3_4_25_39
  next => exact part_0_3_4_25_40
  next => exact part_0_3_4_25_41
  next => exact part_0_3_4_25_52
  next => exact part_0_3_4_25_55
  next => exact part_0_3_4_25_56
  next => exact part_0_3_4_25_57
  next => exact part_0_3_4_25_58

theorem part_0_3_4_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,4,3,0] [35,36,38,40,41,42,43,54,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_26_35
  next => exact part_0_3_4_26_36
  next => exact part_0_3_4_26_38
  next => exact part_0_3_4_26_40
  next => exact part_0_3_4_26_41
  next => exact part_0_3_4_26_42
  next => exact part_0_3_4_26_43
  next => exact part_0_3_4_26_54
  next => exact part_0_3_4_26_57
  next => exact part_0_3_4_26_58

theorem part_0_3_4_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,4,3,0] [36,37,38,40,41,42,43,44,45,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_27_36
  next => exact part_0_3_4_27_37
  next => exact part_0_3_4_27_38
  next => exact part_0_3_4_27_40
  next => exact part_0_3_4_27_41
  next => exact part_0_3_4_27_42
  next => exact part_0_3_4_27_43
  next => exact part_0_3_4_27_44
  next => exact part_0_3_4_27_45
  next => exact part_0_3_4_27_56

theorem part_0_3_4_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,4,3,0]=true := by
  decide +kernel

theorem part_0_3_4 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [4,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [4,3,0] [13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_4_13
  next => exact part_0_3_4_14
  next => exact part_0_3_4_15
  next => exact part_0_3_4_16
  next => exact part_0_3_4_17
  next => exact part_0_3_4_18
  next => exact part_0_3_4_19
  next => exact part_0_3_4_20
  next => exact part_0_3_4_21
  next => exact part_0_3_4_22
  next => exact part_0_3_4_23
  next => exact part_0_3_4_24
  next => exact part_0_3_4_25
  next => exact part_0_3_4_26
  next => exact part_0_3_4_27
  next => exact part_0_3_4_28
  next => exact part_0_3_4_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4
