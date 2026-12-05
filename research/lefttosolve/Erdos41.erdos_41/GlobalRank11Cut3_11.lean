module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_11_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,11,3,0] [37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_12_37
  next => exact part_0_3_11_12_38
  next => exact part_0_3_11_12_39
  next => exact part_0_3_11_12_40
  next => exact part_0_3_11_12_41
  next => exact part_0_3_11_12_42
  next => exact part_0_3_11_12_43
  next => exact part_0_3_11_12_44
  next => exact part_0_3_11_12_45
  next => exact part_0_3_11_12_46
  next => exact part_0_3_11_12_47
  next => exact part_0_3_11_12_48
  next => exact part_0_3_11_12_49
  next => exact part_0_3_11_12_50
  next => exact part_0_3_11_12_51
  next => exact part_0_3_11_12_52
  next => exact part_0_3_11_12_53
  next => exact part_0_3_11_12_54
  next => exact part_0_3_11_12_55
  next => exact part_0_3_11_12_56
  next => exact part_0_3_11_12_57
  next => exact part_0_3_11_12_58

theorem part_0_3_11_13_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,11,3,0] [38,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_13_38
  next => exact part_0_3_11_13_40
  next => exact part_0_3_11_13_41
  next => exact part_0_3_11_13_42
  next => exact part_0_3_11_13_43
  next => exact part_0_3_11_13_44
  next => exact part_0_3_11_13_45
  next => exact part_0_3_11_13_46
  next => exact part_0_3_11_13_47
  next => exact part_0_3_11_13_48
  next => exact part_0_3_11_13_49
  next => exact part_0_3_11_13_50
  next => exact part_0_3_11_13_51
  next => exact part_0_3_11_13_52
  next => exact part_0_3_11_13_53
  next => exact part_0_3_11_13_54
  next => exact part_0_3_11_13_55
  next => exact part_0_3_11_13_56
  next => exact part_0_3_11_13_57
  next => exact part_0_3_11_13_58

theorem part_0_3_11_18_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,11,3,0] [31,35,38,42,45,46,49,50,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_18_31
  next => exact part_0_3_11_18_35
  next => exact part_0_3_11_18_38
  next => exact part_0_3_11_18_42
  next => exact part_0_3_11_18_45
  next => exact part_0_3_11_18_46
  next => exact part_0_3_11_18_49
  next => exact part_0_3_11_18_50
  next => exact part_0_3_11_18_52
  next => exact part_0_3_11_18_53
  next => exact part_0_3_11_18_55
  next => exact part_0_3_11_18_56
  next => exact part_0_3_11_18_57
  next => exact part_0_3_11_18_58

theorem part_0_3_11_20_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,11,3,0] [35,41,44,47,50,52,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_20_35
  next => exact part_0_3_11_20_41
  next => exact part_0_3_11_20_44
  next => exact part_0_3_11_20_47
  next => exact part_0_3_11_20_50
  next => exact part_0_3_11_20_52
  next => exact part_0_3_11_20_53
  next => exact part_0_3_11_20_55
  next => exact part_0_3_11_20_56
  next => exact part_0_3_11_20_58

theorem part_0_3_11_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,11,3,0]=true := by
  decide +kernel

theorem part_0_3_11_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,11,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,11,3,0] [31,39,41,44,47,49,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_11_24_31
  next => exact part_0_3_11_24_39
  next => exact part_0_3_11_24_41
  next => exact part_0_3_11_24_44
  next => exact part_0_3_11_24_47
  next => exact part_0_3_11_24_49
  next => exact part_0_3_11_24_52
  next => exact part_0_3_11_24_54
  next => exact part_0_3_11_24_55
  next => exact part_0_3_11_24_57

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
