import InnerSectorSearch
import ThirtyPotential
namespace PentominoThirty
open PentominoSeventeen
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_2 : Inner.verify 14 14 2 90 (relaxed 2 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_3 : Inner.verify 14 14 3 90 (relaxed 2 3)=true := by decide +kernel

end PentominoThirty
#print axioms PentominoThirty.checked_2_2
#print axioms PentominoThirty.checked_2_3
