import SpentMasks
namespace PentominoSpent

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_0 : validate (depths 0 0) 0 0 (accepts 0 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_1 : validate (depths 0 1) 0 1 (accepts 0 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_2 : validate (depths 0 2) 0 2 (accepts 0 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_3 : validate (depths 0 3) 0 3 (accepts 0 3)=true := by decide +kernel

end PentominoSpent
#print axioms PentominoSpent.checked_0_0
#print axioms PentominoSpent.checked_0_1
#print axioms PentominoSpent.checked_0_2
#print axioms PentominoSpent.checked_0_3
