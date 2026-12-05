module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_7Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_7_20_48
