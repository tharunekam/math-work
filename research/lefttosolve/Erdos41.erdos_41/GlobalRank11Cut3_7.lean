module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_7_12_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,7,3,0] [32,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_12_32
  next => exact part_0_3_7_12_34
  next => exact part_0_3_7_12_35
  next => exact part_0_3_7_12_37
  next => exact part_0_3_7_12_38
  next => exact part_0_3_7_12_39
  next => exact part_0_3_7_12_40
  next => exact part_0_3_7_12_41
  next => exact part_0_3_7_12_42
  next => exact part_0_3_7_12_43
  next => exact part_0_3_7_12_44
  next => exact part_0_3_7_12_45
  next => exact part_0_3_7_12_46
  next => exact part_0_3_7_12_47
  next => exact part_0_3_7_12_48
  next => exact part_0_3_7_12_49
  next => exact part_0_3_7_12_50
  next => exact part_0_3_7_12_51
  next => exact part_0_3_7_12_52
  next => exact part_0_3_7_12_53
  next => exact part_0_3_7_12_54
  next => exact part_0_3_7_12_55
  next => exact part_0_3_7_12_56
  next => exact part_0_3_7_12_57
  next => exact part_0_3_7_12_58

theorem part_0_3_7_16_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,7,3,0] [31,37,40,43,44,46,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_16_31
  next => exact part_0_3_7_16_37
  next => exact part_0_3_7_16_40
  next => exact part_0_3_7_16_43
  next => exact part_0_3_7_16_44
  next => exact part_0_3_7_16_46
  next => exact part_0_3_7_16_47
  next => exact part_0_3_7_16_49
  next => exact part_0_3_7_16_50
  next => exact part_0_3_7_16_51
  next => exact part_0_3_7_16_52
  next => exact part_0_3_7_16_53
  next => exact part_0_3_7_16_54
  next => exact part_0_3_7_16_55
  next => exact part_0_3_7_16_56
  next => exact part_0_3_7_16_57
  next => exact part_0_3_7_16_58

theorem part_0_3_7_19_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,7,3,0] [36,37,40,44,46,48,49,52,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_19_36
  next => exact part_0_3_7_19_37
  next => exact part_0_3_7_19_40
  next => exact part_0_3_7_19_44
  next => exact part_0_3_7_19_46
  next => exact part_0_3_7_19_48
  next => exact part_0_3_7_19_49
  next => exact part_0_3_7_19_52
  next => exact part_0_3_7_19_53
  next => exact part_0_3_7_19_55
  next => exact part_0_3_7_19_56
  next => exact part_0_3_7_19_58

theorem part_0_3_7_20_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [25,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,20,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_20 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [20,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [20,7,3,0] [25,32,35,38,39,42,45,48,49,51,52,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_20_25
  next => exact part_0_3_7_20_32
  next => exact part_0_3_7_20_35
  next => exact part_0_3_7_20_38
  next => exact part_0_3_7_20_39
  next => exact part_0_3_7_20_42
  next => exact part_0_3_7_20_45
  next => exact part_0_3_7_20_48
  next => exact part_0_3_7_20_49
  next => exact part_0_3_7_20_51
  next => exact part_0_3_7_20_52
  next => exact part_0_3_7_20_55
  next => exact part_0_3_7_20_56
  next => exact part_0_3_7_20_58

theorem part_0_3_7_22_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,22,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,3,0] [27,31,35,39,42,43,46,49,50,53,54,55,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_22_27
  next => exact part_0_3_7_22_31
  next => exact part_0_3_7_22_35
  next => exact part_0_3_7_22_39
  next => exact part_0_3_7_22_42
  next => exact part_0_3_7_22_43
  next => exact part_0_3_7_22_46
  next => exact part_0_3_7_22_49
  next => exact part_0_3_7_22_50
  next => exact part_0_3_7_22_53
  next => exact part_0_3_7_22_54
  next => exact part_0_3_7_22_55
  next => exact part_0_3_7_22_57
  next => exact part_0_3_7_22_58

theorem part_0_3_7_23_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,3,0] [28,38,41,44,45,48,51,52,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_23_28
  next => exact part_0_3_7_23_38
  next => exact part_0_3_7_23_41
  next => exact part_0_3_7_23_44
  next => exact part_0_3_7_23_45
  next => exact part_0_3_7_23_48
  next => exact part_0_3_7_23_51
  next => exact part_0_3_7_23_52
  next => exact part_0_3_7_23_54
  next => exact part_0_3_7_23_56
  next => exact part_0_3_7_23_57
  next => exact part_0_3_7_23_58

theorem part_0_3_7_24_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,3,0] [29,33,39,40,43,46,47,50,53,54,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_24_29
  next => exact part_0_3_7_24_33
  next => exact part_0_3_7_24_39
  next => exact part_0_3_7_24_40
  next => exact part_0_3_7_24_43
  next => exact part_0_3_7_24_46
  next => exact part_0_3_7_24_47
  next => exact part_0_3_7_24_50
  next => exact part_0_3_7_24_53
  next => exact part_0_3_7_24_54
  next => exact part_0_3_7_24_56
  next => exact part_0_3_7_24_57

theorem part_0_3_7_25_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,3,0] [30,37,38,41,42,45,48,49,52,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_25_30
  next => exact part_0_3_7_25_37
  next => exact part_0_3_7_25_38
  next => exact part_0_3_7_25_41
  next => exact part_0_3_7_25_42
  next => exact part_0_3_7_25_45
  next => exact part_0_3_7_25_48
  next => exact part_0_3_7_25_49
  next => exact part_0_3_7_25_52
  next => exact part_0_3_7_25_55
  next => exact part_0_3_7_25_56
  next => exact part_0_3_7_25_58

theorem part_0_3_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,3,0]=true := by
  decide +kernel

theorem part_0_3_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,3,0] [12,16,19,20,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_7_12
  next => exact part_0_3_7_16
  next => exact part_0_3_7_19
  next => exact part_0_3_7_20
  next => exact part_0_3_7_22
  next => exact part_0_3_7_23
  next => exact part_0_3_7_24
  next => exact part_0_3_7_25
  next => exact part_0_3_7_26
  next => exact part_0_3_7_27
  next => exact part_0_3_7_28
  next => exact part_0_3_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_7
