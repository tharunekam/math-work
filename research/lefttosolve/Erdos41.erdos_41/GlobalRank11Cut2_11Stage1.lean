module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut2_11Stage0

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_2_11_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,11,2,0] [40,42,45,47,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_16_40
  next => exact part_0_2_11_16_42
  next => exact part_0_2_11_16_45
  next => exact part_0_2_11_16_47
  next => exact part_0_2_11_16_49
  next => exact part_0_2_11_16_50
  next => exact part_0_2_11_16_51
  next => exact part_0_2_11_16_52
  next => exact part_0_2_11_16_53
  next => exact part_0_2_11_16_54
  next => exact part_0_2_11_16_55
  next => exact part_0_2_11_16_56
  next => exact part_0_2_11_16_57
  next => exact part_0_2_11_16_58

theorem part_0_2_11_17_27 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [27,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_17 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [17,11,2,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [17,11,2,0] [27,42,44,46,48,50,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_2_11_17_27
  next => exact part_0_2_11_17_42
  next => exact part_0_2_11_17_44
  next => exact part_0_2_11_17_46
  next => exact part_0_2_11_17_48
  next => exact part_0_2_11_17_50
  next => exact part_0_2_11_17_52
  next => exact part_0_2_11_17_53
  next => exact part_0_2_11_17_54
  next => exact part_0_2_11_17_55
  next => exact part_0_2_11_17_56
  next => exact part_0_2_11_17_57
  next => exact part_0_2_11_17_58

theorem part_0_2_11_19_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,19,11,2,0]=true := by
  decide +kernel

theorem part_0_2_11_19_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,19,11,2,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_2_11_19_56
