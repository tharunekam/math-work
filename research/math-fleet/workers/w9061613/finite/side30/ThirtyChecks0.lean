import InnerSectorSearch
import ThirtyPotential
namespace PentominoThirty
open PentominoSeventeen
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_2 : Inner.verify 14 14 2 90 (relaxed 0 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_3 : Inner.verify 14 14 3 90 (relaxed 0 3)=true := by decide +kernel

end PentominoThirty
#print axioms PentominoThirty.checked_0_2
#print axioms PentominoThirty.checked_0_3
