module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut3_4Stage1

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_4_17
