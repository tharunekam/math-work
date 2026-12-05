module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_7_11_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,11,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [11,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [11,7,1,0] [30,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_11_30
  next => exact part_0_1_7_11_34
  next => exact part_0_1_7_11_35
  next => exact part_0_1_7_11_36
  next => exact part_0_1_7_11_37
  next => exact part_0_1_7_11_38
  next => exact part_0_1_7_11_39
  next => exact part_0_1_7_11_40
  next => exact part_0_1_7_11_41
  next => exact part_0_1_7_11_42
  next => exact part_0_1_7_11_43
  next => exact part_0_1_7_11_44
  next => exact part_0_1_7_11_45
  next => exact part_0_1_7_11_46
  next => exact part_0_1_7_11_47
  next => exact part_0_1_7_11_48
  next => exact part_0_1_7_11_49
  next => exact part_0_1_7_11_50
  next => exact part_0_1_7_11_51
  next => exact part_0_1_7_11_52
  next => exact part_0_1_7_11_53
  next => exact part_0_1_7_11_54
  next => exact part_0_1_7_11_55
  next => exact part_0_1_7_11_56
  next => exact part_0_1_7_11_57
  next => exact part_0_1_7_11_58

theorem part_0_1_7_16_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,7,1,0] [27,35,36,42,43,44,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_16_27
  next => exact part_0_1_7_16_35
  next => exact part_0_1_7_16_36
  next => exact part_0_1_7_16_42
  next => exact part_0_1_7_16_43
  next => exact part_0_1_7_16_44
  next => exact part_0_1_7_16_45
  next => exact part_0_1_7_16_49
  next => exact part_0_1_7_16_50
  next => exact part_0_1_7_16_51
  next => exact part_0_1_7_16_52
  next => exact part_0_1_7_16_53
  next => exact part_0_1_7_16_54
  next => exact part_0_1_7_16_55
  next => exact part_0_1_7_16_56
  next => exact part_0_1_7_16_57
  next => exact part_0_1_7_16_58

theorem part_0_1_7_17_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,7,1,0] [36,38,42,45,46,47,48,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_17_36
  next => exact part_0_1_7_17_38
  next => exact part_0_1_7_17_42
  next => exact part_0_1_7_17_45
  next => exact part_0_1_7_17_46
  next => exact part_0_1_7_17_47
  next => exact part_0_1_7_17_48
  next => exact part_0_1_7_17_52
  next => exact part_0_1_7_17_53
  next => exact part_0_1_7_17_54
  next => exact part_0_1_7_17_55
  next => exact part_0_1_7_17_56
  next => exact part_0_1_7_17_57
  next => exact part_0_1_7_17_58

theorem part_0_1_7_18_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,7,1,0] [33,38,39,44,45,48,49,50,51,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_18_33
  next => exact part_0_1_7_18_38
  next => exact part_0_1_7_18_39
  next => exact part_0_1_7_18_44
  next => exact part_0_1_7_18_45
  next => exact part_0_1_7_18_48
  next => exact part_0_1_7_18_49
  next => exact part_0_1_7_18_50
  next => exact part_0_1_7_18_51
  next => exact part_0_1_7_18_55
  next => exact part_0_1_7_18_56
  next => exact part_0_1_7_18_57
  next => exact part_0_1_7_18_58

theorem part_0_1_7_22_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,22,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [22,7,1,0] [26,32,39,40,41,46,47,48,53,54,55,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_22_26
  next => exact part_0_1_7_22_32
  next => exact part_0_1_7_22_39
  next => exact part_0_1_7_22_40
  next => exact part_0_1_7_22_41
  next => exact part_0_1_7_22_46
  next => exact part_0_1_7_22_47
  next => exact part_0_1_7_22_48
  next => exact part_0_1_7_22_53
  next => exact part_0_1_7_22_54
  next => exact part_0_1_7_22_55
  next => exact part_0_1_7_22_56
  next => exact part_0_1_7_22_57

theorem part_0_1_7_23_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,23,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_23 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [23,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [23,7,1,0] [27,41,42,43,48,49,50,54,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_23_27
  next => exact part_0_1_7_23_41
  next => exact part_0_1_7_23_42
  next => exact part_0_1_7_23_43
  next => exact part_0_1_7_23_48
  next => exact part_0_1_7_23_49
  next => exact part_0_1_7_23_50
  next => exact part_0_1_7_23_54
  next => exact part_0_1_7_23_56
  next => exact part_0_1_7_23_57
  next => exact part_0_1_7_23_58

theorem part_0_1_7_24_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,24,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_24 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [24,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [24,7,1,0] [28,33,39,43,44,45,50,51,52,56,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_24_28
  next => exact part_0_1_7_24_33
  next => exact part_0_1_7_24_39
  next => exact part_0_1_7_24_43
  next => exact part_0_1_7_24_44
  next => exact part_0_1_7_24_45
  next => exact part_0_1_7_24_50
  next => exact part_0_1_7_24_51
  next => exact part_0_1_7_24_52
  next => exact part_0_1_7_24_56
  next => exact part_0_1_7_24_57

theorem part_0_1_7_25_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,7,1,0] [29,35,40,41,45,46,47,52,53,54,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_25_29
  next => exact part_0_1_7_25_35
  next => exact part_0_1_7_25_40
  next => exact part_0_1_7_25_41
  next => exact part_0_1_7_25_45
  next => exact part_0_1_7_25_46
  next => exact part_0_1_7_25_47
  next => exact part_0_1_7_25_52
  next => exact part_0_1_7_25_53
  next => exact part_0_1_7_25_54
  next => exact part_0_1_7_25_58

theorem part_0_1_7_26_30 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [30,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,26,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,7,1,0] [30,35,36,37,41,42,43,47,48,49,54,55,56] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_26_30
  next => exact part_0_1_7_26_35
  next => exact part_0_1_7_26_36
  next => exact part_0_1_7_26_37
  next => exact part_0_1_7_26_41
  next => exact part_0_1_7_26_42
  next => exact part_0_1_7_26_43
  next => exact part_0_1_7_26_47
  next => exact part_0_1_7_26_48
  next => exact part_0_1_7_26_49
  next => exact part_0_1_7_26_54
  next => exact part_0_1_7_26_55
  next => exact part_0_1_7_26_56

theorem part_0_1_7_27_31 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [31,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,27,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [27,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [27,7,1,0] [31,36,38,42,43,44,45,49,50,51,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_27_31
  next => exact part_0_1_7_27_36
  next => exact part_0_1_7_27_38
  next => exact part_0_1_7_27_42
  next => exact part_0_1_7_27_43
  next => exact part_0_1_7_27_44
  next => exact part_0_1_7_27_45
  next => exact part_0_1_7_27_49
  next => exact part_0_1_7_27_50
  next => exact part_0_1_7_27_51
  next => exact part_0_1_7_27_56
  next => exact part_0_1_7_27_57
  next => exact part_0_1_7_27_58

theorem part_0_1_7_28_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,28,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [28,7,1,0] [32,37,38,39,44,45,46,47,51,52,53,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_28_32
  next => exact part_0_1_7_28_37
  next => exact part_0_1_7_28_38
  next => exact part_0_1_7_28_39
  next => exact part_0_1_7_28_44
  next => exact part_0_1_7_28_45
  next => exact part_0_1_7_28_46
  next => exact part_0_1_7_28_47
  next => exact part_0_1_7_28_51
  next => exact part_0_1_7_28_52
  next => exact part_0_1_7_28_53
  next => exact part_0_1_7_28_58

theorem part_0_1_7_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,7,1,0]=true := by
  decide +kernel

theorem part_0_1_7 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [7,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [7,1,0] [11,16,17,18,22,23,24,25,26,27,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_7_11
  next => exact part_0_1_7_16
  next => exact part_0_1_7_17
  next => exact part_0_1_7_18
  next => exact part_0_1_7_22
  next => exact part_0_1_7_23
  next => exact part_0_1_7_24
  next => exact part_0_1_7_25
  next => exact part_0_1_7_26
  next => exact part_0_1_7_27
  next => exact part_0_1_7_28
  next => exact part_0_1_7_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_7
