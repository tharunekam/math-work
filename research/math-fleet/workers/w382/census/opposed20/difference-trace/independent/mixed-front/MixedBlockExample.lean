import MixedBlockCut

namespace Erdos142Interval90.MixedBlockCut
open Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def thirteenSiteSeed : List Nat := [14,16,31,38,39,40,52,56,58,62,64,65,66]

private def nearBlock : Block := {
  slots := [45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66]
  forbidden := [45,46,47,48,49,54,59,60,63]
  unitRows := [(31,7),(40,6),(38,9),(14,17),(31,9),(52,2),(56,3),(52,4),(62,1)]
  localRows := [(50,1),(51,2),(51,5),(52,3),(53,4),(55,1),(55,3)]
  limit := 10 }

private def farBlock : Block := {
  slots := [67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89]
  forbidden := [67,68,70,76,78,80,85,86,88,89]
  unitRows := [(64,1),(62,2),(52,6),(40,12),(39,13),(38,14),(16,23),(14,24),(16,24),(14,25)]
  localRows := [(69,2),(69,4),(69,5),(69,6),(71,1),(71,2),(71,4),(72,1),(72,5),(73,2),(75,2),(75,4),(77,2),(81,1)]
  limit := 9 }

theorem thirteen_site_right_bound {w : Nat} (free : ∀ a d, ¬Window w a d)
    (known : included w thirteenSiteSeed) : rightCount w ≤ 19 := by
  exact paired_bound free known nearBlock farBlock (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms thirteen_site_right_bound

end Erdos142Interval90.MixedBlockCut
