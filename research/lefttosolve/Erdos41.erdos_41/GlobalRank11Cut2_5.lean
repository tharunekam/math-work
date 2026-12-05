module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_5_14_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,14,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_14 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [14,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [14,5,2,0] [27,34,36,39,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_14_27
  next => exact part_0_2_5_14_34
  next => exact part_0_2_5_14_36
  next => exact part_0_2_5_14_39
  next => exact part_0_2_5_14_41
  next => exact part_0_2_5_14_43
  next => exact part_0_2_5_14_44
  next => exact part_0_2_5_14_45
  next => exact part_0_2_5_14_46
  next => exact part_0_2_5_14_47
  next => exact part_0_2_5_14_48
  next => exact part_0_2_5_14_49
  next => exact part_0_2_5_14_50
  next => exact part_0_2_5_14_51
  next => exact part_0_2_5_14_52
  next => exact part_0_2_5_14_53
  next => exact part_0_2_5_14_54
  next => exact part_0_2_5_14_55
  next => exact part_0_2_5_14_56
  next => exact part_0_2_5_14_57
  next => exact part_0_2_5_14_58

theorem part_0_2_5_16_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,5,2,0] [31,36,39,40,42,45,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_16_31
  next => exact part_0_2_5_16_36
  next => exact part_0_2_5_16_39
  next => exact part_0_2_5_16_40
  next => exact part_0_2_5_16_42
  next => exact part_0_2_5_16_45
  next => exact part_0_2_5_16_47
  next => exact part_0_2_5_16_49
  next => exact part_0_2_5_16_50
  next => exact part_0_2_5_16_51
  next => exact part_0_2_5_16_52
  next => exact part_0_2_5_16_53
  next => exact part_0_2_5_16_54
  next => exact part_0_2_5_16_55
  next => exact part_0_2_5_16_56
  next => exact part_0_2_5_16_57
  next => exact part_0_2_5_16_58

theorem part_0_2_5_17_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,5,2,0] [28,33,38,40,42,43,45,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_17_28
  next => exact part_0_2_5_17_33
  next => exact part_0_2_5_17_38
  next => exact part_0_2_5_17_40
  next => exact part_0_2_5_17_42
  next => exact part_0_2_5_17_43
  next => exact part_0_2_5_17_45
  next => exact part_0_2_5_17_48
  next => exact part_0_2_5_17_50
  next => exact part_0_2_5_17_52
  next => exact part_0_2_5_17_53
  next => exact part_0_2_5_17_54
  next => exact part_0_2_5_17_55
  next => exact part_0_2_5_17_56
  next => exact part_0_2_5_17_57
  next => exact part_0_2_5_17_58

theorem part_0_2_5_18_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,5,2,0] [30,35,40,42,43,45,46,48,51,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_18_30
  next => exact part_0_2_5_18_35
  next => exact part_0_2_5_18_40
  next => exact part_0_2_5_18_42
  next => exact part_0_2_5_18_43
  next => exact part_0_2_5_18_45
  next => exact part_0_2_5_18_46
  next => exact part_0_2_5_18_48
  next => exact part_0_2_5_18_51
  next => exact part_0_2_5_18_53
  next => exact part_0_2_5_18_55
  next => exact part_0_2_5_18_56
  next => exact part_0_2_5_18_57
  next => exact part_0_2_5_18_58

theorem part_0_2_5_19_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,5,2,0] [32,37,42,44,45,46,48,49,51,54,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_19_32
  next => exact part_0_2_5_19_37
  next => exact part_0_2_5_19_42
  next => exact part_0_2_5_19_44
  next => exact part_0_2_5_19_45
  next => exact part_0_2_5_19_46
  next => exact part_0_2_5_19_48
  next => exact part_0_2_5_19_49
  next => exact part_0_2_5_19_51
  next => exact part_0_2_5_19_54
  next => exact part_0_2_5_19_56
  next => exact part_0_2_5_19_58

theorem part_0_2_5_20_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,20,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,5,2,0] [31,34,39,44,46,47,48,49,51,52,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_20_31
  next => exact part_0_2_5_20_34
  next => exact part_0_2_5_20_39
  next => exact part_0_2_5_20_44
  next => exact part_0_2_5_20_46
  next => exact part_0_2_5_20_47
  next => exact part_0_2_5_20_48
  next => exact part_0_2_5_20_49
  next => exact part_0_2_5_20_51
  next => exact part_0_2_5_20_52
  next => exact part_0_2_5_20_54
  next => exact part_0_2_5_20_57

theorem part_0_2_5_21_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,21,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,5,2,0] [30,33,36,41,46,48,49,50,51,52,54,55,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_21_30
  next => exact part_0_2_5_21_33
  next => exact part_0_2_5_21_36
  next => exact part_0_2_5_21_41
  next => exact part_0_2_5_21_46
  next => exact part_0_2_5_21_48
  next => exact part_0_2_5_21_49
  next => exact part_0_2_5_21_50
  next => exact part_0_2_5_21_51
  next => exact part_0_2_5_21_52
  next => exact part_0_2_5_21_54
  next => exact part_0_2_5_21_55
  next => exact part_0_2_5_21_57

theorem part_0_2_5_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,5,2,0] [31,35,38,43,48,50,51,52,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_22_31
  next => exact part_0_2_5_22_35
  next => exact part_0_2_5_22_38
  next => exact part_0_2_5_22_43
  next => exact part_0_2_5_22_48
  next => exact part_0_2_5_22_50
  next => exact part_0_2_5_22_51
  next => exact part_0_2_5_22_52
  next => exact part_0_2_5_22_53
  next => exact part_0_2_5_22_54
  next => exact part_0_2_5_22_55
  next => exact part_0_2_5_22_57
  next => exact part_0_2_5_22_58

theorem part_0_2_5_23_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,5,2,0] [34,35,37,40,45,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_23_34
  next => exact part_0_2_5_23_35
  next => exact part_0_2_5_23_37
  next => exact part_0_2_5_23_40
  next => exact part_0_2_5_23_45
  next => exact part_0_2_5_23_50
  next => exact part_0_2_5_23_52
  next => exact part_0_2_5_23_53
  next => exact part_0_2_5_23_54
  next => exact part_0_2_5_23_55
  next => exact part_0_2_5_23_56
  next => exact part_0_2_5_23_57
  next => exact part_0_2_5_23_58

theorem part_0_2_5_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,24,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,5,2,0] [33,37,39,42,47,52,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_24_33
  next => exact part_0_2_5_24_37
  next => exact part_0_2_5_24_39
  next => exact part_0_2_5_24_42
  next => exact part_0_2_5_24_47
  next => exact part_0_2_5_24_52
  next => exact part_0_2_5_24_54
  next => exact part_0_2_5_24_55
  next => exact part_0_2_5_24_56
  next => exact part_0_2_5_24_57
  next => exact part_0_2_5_24_58

theorem part_0_2_5_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,5,2,0] [34,36,37,38,39,41,44,49,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_25_34
  next => exact part_0_2_5_25_36
  next => exact part_0_2_5_25_37
  next => exact part_0_2_5_25_38
  next => exact part_0_2_5_25_39
  next => exact part_0_2_5_25_41
  next => exact part_0_2_5_25_44
  next => exact part_0_2_5_25_49
  next => exact part_0_2_5_25_54
  next => exact part_0_2_5_25_56
  next => exact part_0_2_5_25_57
  next => exact part_0_2_5_25_58

theorem part_0_2_5_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,26,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,5,2,0] [35,37,40,41,43,46,51,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_26_35
  next => exact part_0_2_5_26_37
  next => exact part_0_2_5_26_40
  next => exact part_0_2_5_26_41
  next => exact part_0_2_5_26_43
  next => exact part_0_2_5_26_46
  next => exact part_0_2_5_26_51
  next => exact part_0_2_5_26_56
  next => exact part_0_2_5_26_58

theorem part_0_2_5_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,5,2,0] [36,39,40,41,42,43,45,48,53,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_27_36
  next => exact part_0_2_5_27_39
  next => exact part_0_2_5_27_40
  next => exact part_0_2_5_27_41
  next => exact part_0_2_5_27_42
  next => exact part_0_2_5_27_43
  next => exact part_0_2_5_27_45
  next => exact part_0_2_5_27_48
  next => exact part_0_2_5_27_53
  next => exact part_0_2_5_27_58

theorem part_0_2_5_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,29,5,2,0]=true := by
  decide +kernel

theorem part_0_2_5_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [29,5,2,0] [38,40,42,43,44,45,46,47,49,52,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_29_38
  next => exact part_0_2_5_29_40
  next => exact part_0_2_5_29_42
  next => exact part_0_2_5_29_43
  next => exact part_0_2_5_29_44
  next => exact part_0_2_5_29_45
  next => exact part_0_2_5_29_46
  next => exact part_0_2_5_29_47
  next => exact part_0_2_5_29_49
  next => exact part_0_2_5_29_52
  next => exact part_0_2_5_29_57

theorem part_0_2_5 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [5,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [5,2,0] [14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_5_14
  next => exact part_0_2_5_16
  next => exact part_0_2_5_17
  next => exact part_0_2_5_18
  next => exact part_0_2_5_19
  next => exact part_0_2_5_20
  next => exact part_0_2_5_21
  next => exact part_0_2_5_22
  next => exact part_0_2_5_23
  next => exact part_0_2_5_24
  next => exact part_0_2_5_25
  next => exact part_0_2_5_26
  next => exact part_0_2_5_27
  next => exact part_0_2_5_28
  next => exact part_0_2_5_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_5
