module
prelude
public import FrontierCachedSplit
public import FrontierUniquePath
public import CertifiedClosedTwelveLane4Z11Part7

@[expose] public section
namespace Erdos41.CertifiedClosedTwelveProof
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false

theorem off_0_4_11_17_62 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [62,17,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_17 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 8 4 [17,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 7 4 [17,11,4,0] [42,44,46,48,49,50,52,53,54,55,56,57,58,59,60,61,62] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_17_42
  next => exact off_0_4_11_17_44
  next => exact off_0_4_11_17_46
  next => exact off_0_4_11_17_48
  next => exact off_0_4_11_17_49
  next => exact off_0_4_11_17_50
  next => exact off_0_4_11_17_52
  next => exact off_0_4_11_17_53
  next => exact off_0_4_11_17_54
  next => exact off_0_4_11_17_55
  next => exact off_0_4_11_17_56
  next => exact off_0_4_11_17_57
  next => exact off_0_4_11_17_58
  next => exact off_0_4_11_17_59
  next => exact off_0_4_11_17_60
  next => exact off_0_4_11_17_61
  next => exact off_0_4_11_17_62

theorem off_0_4_11_20_37_75 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [75,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_76 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [76,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_82 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [82,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_93 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [93,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_95 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [95,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_97 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [97,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_98 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [98,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_102 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [102,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_106 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [106,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,37,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_37 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [37,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [37,20,11,4,0] [75,76,82,84,88,92,93,95,97,98,99,101,102,104,105,106,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_37_75
  next => exact off_0_4_11_20_37_76
  next => exact off_0_4_11_20_37_82
  next => exact off_0_4_11_20_37_84
  next => exact off_0_4_11_20_37_88
  next => exact off_0_4_11_20_37_92
  next => exact off_0_4_11_20_37_93
  next => exact off_0_4_11_20_37_95
  next => exact off_0_4_11_20_37_97
  next => exact off_0_4_11_20_37_98
  next => exact off_0_4_11_20_37_99
  next => exact off_0_4_11_20_37_101
  next => exact off_0_4_11_20_37_102
  next => exact off_0_4_11_20_37_104
  next => exact off_0_4_11_20_37_105
  next => exact off_0_4_11_20_37_106
  next => exact off_0_4_11_20_37_108

theorem off_0_4_11_20_39_72 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [72,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_73 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [73,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_80 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [80,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_84 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [84,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_88 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [88,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_91 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [91,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_92 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [92,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_96 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [96,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_99 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [99,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_100 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [100,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_101 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [101,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_103 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [103,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_104 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [104,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_105 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [105,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_107 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [107,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39_108 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 6 6 [108,39,20,11,4,0]=true := by
  decide +kernel

theorem off_0_4_11_20_39 : FrontierCachedSearch.run 865 (fun i => 667*i^3/1331) 7 5 [39,20,11,4,0]=true := by
  apply FrontierCachedSplit.children 865 (fun i => 667*i^3/1331) 6 5 [39,20,11,4,0] [72,73,80,84,88,91,92,96,99,100,101,103,104,105,107,108] (by decide) (by decide) (by decide +kernel)
  apply List.all_eq_true.mpr
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  next => exact off_0_4_11_20_39_72
  next => exact off_0_4_11_20_39_73
  next => exact off_0_4_11_20_39_80
  next => exact off_0_4_11_20_39_84
  next => exact off_0_4_11_20_39_88
  next => exact off_0_4_11_20_39_91
  next => exact off_0_4_11_20_39_92
  next => exact off_0_4_11_20_39_96
  next => exact off_0_4_11_20_39_99
  next => exact off_0_4_11_20_39_100
  next => exact off_0_4_11_20_39_101
  next => exact off_0_4_11_20_39_103
  next => exact off_0_4_11_20_39_104
  next => exact off_0_4_11_20_39_105
  next => exact off_0_4_11_20_39_107
  next => exact off_0_4_11_20_39_108

end Erdos41.CertifiedClosedTwelveProof
#print axioms Erdos41.CertifiedClosedTwelveProof.off_0_4_11_20_39
