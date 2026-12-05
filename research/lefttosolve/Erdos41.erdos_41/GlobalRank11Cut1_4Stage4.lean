module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Stage3

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_4_16_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,16,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_16 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [16,4,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [16,4,1,0] [26,37,38,39,41,42,45,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_4_16_26
  next => exact part_0_1_4_16_37
  next => exact part_0_1_4_16_38
  next => exact part_0_1_4_16_39
  next => exact part_0_1_4_16_41
  next => exact part_0_1_4_16_42
  next => exact part_0_1_4_16_45
  next => exact part_0_1_4_16_49
  next => exact part_0_1_4_16_50
  next => exact part_0_1_4_16_51
  next => exact part_0_1_4_16_52
  next => exact part_0_1_4_16_53
  next => exact part_0_1_4_16_54
  next => exact part_0_1_4_16_55
  next => exact part_0_1_4_16_56
  next => exact part_0_1_4_16_57
  next => exact part_0_1_4_16_58

theorem part_0_1_4_17_28 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [28,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,17,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_17_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,17,4,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_17_58
