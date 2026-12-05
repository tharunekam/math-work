module
prelude
public import FrontierCachedSplit
public import GlobalRank11Cut1_4Finish2

@[expose] public section
namespace Erdos41.GlobalRank11Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000000
set_option exponentiation.threshold 65536
set_option Elab.async false


theorem part_0_1_4_26_36 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [36,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_38 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [38,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_40 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [40,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_41 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [41,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_42 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [42,26,4,1,0]=true := by
  decide +kernel

theorem part_0_1_4_26_43 : FrontierCachedSearch.run 618 (fun i => (119*i^3-1)/256) 6 5 [43,26,4,1,0]=true := by
  decide +kernel

end Erdos41.GlobalRank11Certificate
#print axioms Erdos41.GlobalRank11Certificate.part_0_1_4_26_43
