module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part10

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_20_59 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [59,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [62,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_67 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [67,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_94 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [94,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,61,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_61 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [61,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [61,20,11,4,0] [62,67,78,80,87,89,94,96,99,103,105,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_61_62
  next => exact off_0_4_11_20_61_67
  next => exact off_0_4_11_20_61_78
  next => exact off_0_4_11_20_61_80
  next => exact off_0_4_11_20_61_87
  next => exact off_0_4_11_20_61_89
  next => exact off_0_4_11_20_61_94
  next => exact off_0_4_11_20_61_96
  next => exact off_0_4_11_20_61_99
  next => exact off_0_4_11_20_61_103
  next => exact off_0_4_11_20_61_105
  next => exact off_0_4_11_20_61_108

theorem off_0_4_11_20_62_63 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [63,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_68 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [68,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_79 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [79,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_81 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [81,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_90 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [90,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,62,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [62,20,11,4,0] [63,68,79,81,90,92,96,99,101,103,105,107] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_62_63
  next => exact off_0_4_11_20_62_68
  next => exact off_0_4_11_20_62_79
  next => exact off_0_4_11_20_62_81
  next => exact off_0_4_11_20_62_90
  next => exact off_0_4_11_20_62_92
  next => exact off_0_4_11_20_62_96
  next => exact off_0_4_11_20_62_99
  next => exact off_0_4_11_20_62_101
  next => exact off_0_4_11_20_62_103
  next => exact off_0_4_11_20_62_105
  next => exact off_0_4_11_20_62_107

theorem off_0_4_11_20 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [20,11,4,0] [37,39,41,46,48,50,53,54,55,57,58,59,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_37
  next => exact off_0_4_11_20_39
  next => exact off_0_4_11_20_41
  next => exact off_0_4_11_20_46
  next => exact off_0_4_11_20_48
  next => exact off_0_4_11_20_50
  next => exact off_0_4_11_20_53
  next => exact off_0_4_11_20_54
  next => exact off_0_4_11_20_55
  next => exact off_0_4_11_20_57
  next => exact off_0_4_11_20_58
  next => exact off_0_4_11_20_59
  next => exact off_0_4_11_20_61
  next => exact off_0_4_11_20_62

theorem off_0_4_11_21_30_74 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [74,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_78 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [78,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_83 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [83,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_85 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [85,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_87 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [87,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_89 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [89,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,30,21,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_21_30_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,30,21,11,4,0]=true := by
  decide +kernel

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_21_30_92
