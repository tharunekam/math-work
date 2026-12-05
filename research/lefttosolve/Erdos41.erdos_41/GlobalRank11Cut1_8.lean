module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_8_11_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,11,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [11,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [11,8,1,0] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_11_34
  next => exact part_0_1_8_11_35
  next => exact part_0_1_8_11_36
  next => exact part_0_1_8_11_37
  next => exact part_0_1_8_11_38
  next => exact part_0_1_8_11_39
  next => exact part_0_1_8_11_40
  next => exact part_0_1_8_11_41
  next => exact part_0_1_8_11_42
  next => exact part_0_1_8_11_43
  next => exact part_0_1_8_11_44
  next => exact part_0_1_8_11_45
  next => exact part_0_1_8_11_46
  next => exact part_0_1_8_11_47
  next => exact part_0_1_8_11_48
  next => exact part_0_1_8_11_49
  next => exact part_0_1_8_11_50
  next => exact part_0_1_8_11_51
  next => exact part_0_1_8_11_52
  next => exact part_0_1_8_11_53
  next => exact part_0_1_8_11_54
  next => exact part_0_1_8_11_55
  next => exact part_0_1_8_11_56
  next => exact part_0_1_8_11_57
  next => exact part_0_1_8_11_58

theorem part_0_1_8_13_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,13,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_13 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [13,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [13,8,1,0] [35,36,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_13_35
  next => exact part_0_1_8_13_36
  next => exact part_0_1_8_13_40
  next => exact part_0_1_8_13_41
  next => exact part_0_1_8_13_42
  next => exact part_0_1_8_13_43
  next => exact part_0_1_8_13_44
  next => exact part_0_1_8_13_45
  next => exact part_0_1_8_13_46
  next => exact part_0_1_8_13_47
  next => exact part_0_1_8_13_48
  next => exact part_0_1_8_13_49
  next => exact part_0_1_8_13_50
  next => exact part_0_1_8_13_51
  next => exact part_0_1_8_13_52
  next => exact part_0_1_8_13_53
  next => exact part_0_1_8_13_54
  next => exact part_0_1_8_13_55
  next => exact part_0_1_8_13_56
  next => exact part_0_1_8_13_57
  next => exact part_0_1_8_13_58

theorem part_0_1_8_18_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,8,1,0] [30,31,39,40,41,47,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_18_30
  next => exact part_0_1_8_18_31
  next => exact part_0_1_8_18_39
  next => exact part_0_1_8_18_40
  next => exact part_0_1_8_18_41
  next => exact part_0_1_8_18_47
  next => exact part_0_1_8_18_48
  next => exact part_0_1_8_18_49
  next => exact part_0_1_8_18_50
  next => exact part_0_1_8_18_51
  next => exact part_0_1_8_18_55
  next => exact part_0_1_8_18_56
  next => exact part_0_1_8_18_57
  next => exact part_0_1_8_18_58

theorem part_0_1_8_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,8,1,0] [32,40,42,43,47,50,51,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_19_32
  next => exact part_0_1_8_19_40
  next => exact part_0_1_8_19_42
  next => exact part_0_1_8_19_43
  next => exact part_0_1_8_19_47
  next => exact part_0_1_8_19_50
  next => exact part_0_1_8_19_51
  next => exact part_0_1_8_19_52
  next => exact part_0_1_8_19_53
  next => exact part_0_1_8_19_54
  next => exact part_0_1_8_19_58

theorem part_0_1_8_20_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,8,1,0] [37,42,43,45,49,50,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_20_37
  next => exact part_0_1_8_20_42
  next => exact part_0_1_8_20_43
  next => exact part_0_1_8_20_45
  next => exact part_0_1_8_20_49
  next => exact part_0_1_8_20_50
  next => exact part_0_1_8_20_53
  next => exact part_0_1_8_20_54
  next => exact part_0_1_8_20_55
  next => exact part_0_1_8_20_56
  next => exact part_0_1_8_20_57

theorem part_0_1_8_21_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,8,1,0] [32,38,39,44,45,46,51,52,53,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_21_32
  next => exact part_0_1_8_21_38
  next => exact part_0_1_8_21_39
  next => exact part_0_1_8_21_44
  next => exact part_0_1_8_21_45
  next => exact part_0_1_8_21_46
  next => exact part_0_1_8_21_51
  next => exact part_0_1_8_21_52
  next => exact part_0_1_8_21_53
  next => exact part_0_1_8_21_56
  next => exact part_0_1_8_21_57
  next => exact part_0_1_8_21_58

theorem part_0_1_8_25_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,8,1,0] [28,30,36,38,44,45,46,47,52,53,54,55] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_25_28
  next => exact part_0_1_8_25_30
  next => exact part_0_1_8_25_36
  next => exact part_0_1_8_25_38
  next => exact part_0_1_8_25_44
  next => exact part_0_1_8_25_45
  next => exact part_0_1_8_25_46
  next => exact part_0_1_8_25_47
  next => exact part_0_1_8_25_52
  next => exact part_0_1_8_25_53
  next => exact part_0_1_8_25_54
  next => exact part_0_1_8_25_55

theorem part_0_1_8_26_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,8,1,0] [29,31,38,46,47,48,49,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_26_29
  next => exact part_0_1_8_26_31
  next => exact part_0_1_8_26_38
  next => exact part_0_1_8_26_46
  next => exact part_0_1_8_26_47
  next => exact part_0_1_8_26_48
  next => exact part_0_1_8_26_49
  next => exact part_0_1_8_26_54
  next => exact part_0_1_8_26_55
  next => exact part_0_1_8_26_56
  next => exact part_0_1_8_26_57

theorem part_0_1_8_27_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,8,1,0] [30,32,37,44,48,49,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_27_30
  next => exact part_0_1_8_27_32
  next => exact part_0_1_8_27_37
  next => exact part_0_1_8_27_44
  next => exact part_0_1_8_27_48
  next => exact part_0_1_8_27_49
  next => exact part_0_1_8_27_50
  next => exact part_0_1_8_27_51
  next => exact part_0_1_8_27_56
  next => exact part_0_1_8_27_57
  next => exact part_0_1_8_27_58

theorem part_0_1_8_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,8,1,0]=true := by
  decide +kernel

theorem part_0_1_8 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [8,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [8,1,0] [11,13,18,19,20,21,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_8_11
  next => exact part_0_1_8_13
  next => exact part_0_1_8_18
  next => exact part_0_1_8_19
  next => exact part_0_1_8_20
  next => exact part_0_1_8_21
  next => exact part_0_1_8_25
  next => exact part_0_1_8_26
  next => exact part_0_1_8_27
  next => exact part_0_1_8_28
  next => exact part_0_1_8_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_8
