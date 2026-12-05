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

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_3_10_12_37
