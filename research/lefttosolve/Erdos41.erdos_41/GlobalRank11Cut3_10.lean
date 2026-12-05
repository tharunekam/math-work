module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_3_10_11_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,11,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_11 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [11,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [11,10,3,0] [34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_11_34
  next => exact part_0_3_10_11_35
  next => exact part_0_3_10_11_36
  next => exact part_0_3_10_11_37
  next => exact part_0_3_10_11_38
  next => exact part_0_3_10_11_39
  next => exact part_0_3_10_11_40
  next => exact part_0_3_10_11_41
  next => exact part_0_3_10_11_42
  next => exact part_0_3_10_11_43
  next => exact part_0_3_10_11_44
  next => exact part_0_3_10_11_45
  next => exact part_0_3_10_11_46
  next => exact part_0_3_10_11_47
  next => exact part_0_3_10_11_48
  next => exact part_0_3_10_11_49
  next => exact part_0_3_10_11_50
  next => exact part_0_3_10_11_51
  next => exact part_0_3_10_11_52
  next => exact part_0_3_10_11_53
  next => exact part_0_3_10_11_54
  next => exact part_0_3_10_11_55
  next => exact part_0_3_10_11_56
  next => exact part_0_3_10_11_57
  next => exact part_0_3_10_11_58

theorem part_0_3_10_12_35 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [35,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,10,3,0] [35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_12_35
  next => exact part_0_3_10_12_37
  next => exact part_0_3_10_12_38
  next => exact part_0_3_10_12_39
  next => exact part_0_3_10_12_40
  next => exact part_0_3_10_12_41
  next => exact part_0_3_10_12_42
  next => exact part_0_3_10_12_43
  next => exact part_0_3_10_12_44
  next => exact part_0_3_10_12_45
  next => exact part_0_3_10_12_46
  next => exact part_0_3_10_12_47
  next => exact part_0_3_10_12_48
  next => exact part_0_3_10_12_49
  next => exact part_0_3_10_12_50
  next => exact part_0_3_10_12_51
  next => exact part_0_3_10_12_52
  next => exact part_0_3_10_12_53
  next => exact part_0_3_10_12_54
  next => exact part_0_3_10_12_55
  next => exact part_0_3_10_12_56
  next => exact part_0_3_10_12_57
  next => exact part_0_3_10_12_58

theorem part_0_3_10_18_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,18,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_18 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [18,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [18,10,3,0] [37,42,45,47,49,50,52,53,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_18_37
  next => exact part_0_3_10_18_42
  next => exact part_0_3_10_18_45
  next => exact part_0_3_10_18_47
  next => exact part_0_3_10_18_49
  next => exact part_0_3_10_18_50
  next => exact part_0_3_10_18_52
  next => exact part_0_3_10_18_53
  next => exact part_0_3_10_18_55
  next => exact part_0_3_10_18_56
  next => exact part_0_3_10_18_57
  next => exact part_0_3_10_18_58

theorem part_0_3_10_19_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,19,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_19 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [19,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [19,10,3,0] [34,40,43,46,49,50,52,53,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_19_34
  next => exact part_0_3_10_19_40
  next => exact part_0_3_10_19_43
  next => exact part_0_3_10_19_46
  next => exact part_0_3_10_19_49
  next => exact part_0_3_10_19_50
  next => exact part_0_3_10_19_52
  next => exact part_0_3_10_19_53
  next => exact part_0_3_10_19_55
  next => exact part_0_3_10_19_56
  next => exact part_0_3_10_19_58

theorem part_0_3_10_21_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,21,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_21 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [21,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [21,10,3,0] [33,37,40,44,47,48,51,54,55,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_21_33
  next => exact part_0_3_10_21_37
  next => exact part_0_3_10_21_40
  next => exact part_0_3_10_21_44
  next => exact part_0_3_10_21_47
  next => exact part_0_3_10_21_48
  next => exact part_0_3_10_21_51
  next => exact part_0_3_10_21_54
  next => exact part_0_3_10_21_55
  next => exact part_0_3_10_21_56
  next => exact part_0_3_10_21_58

theorem part_0_3_10_22 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [22,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [26,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,25,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_25 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [25,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [25,10,3,0] [26,34,41,46,48,49,51,52,56,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_25_26
  next => exact part_0_3_10_25_34
  next => exact part_0_3_10_25_41
  next => exact part_0_3_10_25_46
  next => exact part_0_3_10_25_48
  next => exact part_0_3_10_25_49
  next => exact part_0_3_10_25_51
  next => exact part_0_3_10_25_52
  next => exact part_0_3_10_25_56
  next => exact part_0_3_10_25_58

theorem part_0_3_10_26_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,26,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_26 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [26,10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [26,10,3,0] [28,37,38,41,44,47,48,50,51,53,54,57] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_26_28
  next => exact part_0_3_10_26_37
  next => exact part_0_3_10_26_38
  next => exact part_0_3_10_26_41
  next => exact part_0_3_10_26_44
  next => exact part_0_3_10_26_47
  next => exact part_0_3_10_26_48
  next => exact part_0_3_10_26_50
  next => exact part_0_3_10_26_51
  next => exact part_0_3_10_26_53
  next => exact part_0_3_10_26_54
  next => exact part_0_3_10_26_57

theorem part_0_3_10_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [28,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [29,10,3,0]=true := by
  decide +kernel

theorem part_0_3_10 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 8 3 [10,3,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 7 3 [10,3,0] [11,12,18,19,21,22,25,26,28,29] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_3_10_11
  next => exact part_0_3_10_12
  next => exact part_0_3_10_18
  next => exact part_0_3_10_19
  next => exact part_0_3_10_21
  next => exact part_0_3_10_22
  next => exact part_0_3_10_25
  next => exact part_0_3_10_26
  next => exact part_0_3_10_28
  next => exact part_0_3_10_29

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_10
