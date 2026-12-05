module
prelude
public import FrontierCachedSplit

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem part_0_1_5_12_32 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [32,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_33 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [33,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_37 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [37,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_44 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [44,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_45 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [45,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_46 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [46,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_47 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [47,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_48 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [48,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_49 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [49,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_50 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [50,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_51 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [51,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_52 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [52,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_53 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [53,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_54 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [54,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_55 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [55,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_56 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [56,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_57 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [57,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12_58 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [58,12,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_12 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 7 4 [12,5,1,0]=true := by
  apply FrontierCachedSplit.children 618 (fun i => (119*i^3-1)/256) 6 4 [12,5,1,0] [32,33,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact part_0_1_5_12_32
  next => exact part_0_1_5_12_33
  next => exact part_0_1_5_12_37
  next => exact part_0_1_5_12_38
  next => exact part_0_1_5_12_39
  next => exact part_0_1_5_12_40
  next => exact part_0_1_5_12_41
  next => exact part_0_1_5_12_42
  next => exact part_0_1_5_12_43
  next => exact part_0_1_5_12_44
  next => exact part_0_1_5_12_45
  next => exact part_0_1_5_12_46
  next => exact part_0_1_5_12_47
  next => exact part_0_1_5_12_48
  next => exact part_0_1_5_12_49
  next => exact part_0_1_5_12_50
  next => exact part_0_1_5_12_51
  next => exact part_0_1_5_12_52
  next => exact part_0_1_5_12_53
  next => exact part_0_1_5_12_54
  next => exact part_0_1_5_12_55
  next => exact part_0_1_5_12_56
  next => exact part_0_1_5_12_57
  next => exact part_0_1_5_12_58

theorem part_0_1_5_16_29 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [29,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_34 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [34,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_39 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [39,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,16,5,1,0]=true := by
  decide +kernel

theorem part_0_1_5_16_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,16,5,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_5_16_41
