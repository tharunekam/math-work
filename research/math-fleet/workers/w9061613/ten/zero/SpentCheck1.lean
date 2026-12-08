import SpentMasks
namespace PentominoSpent

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_1_0 : validate (depths 1 0) 1 0 (accepts 1 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_1_1 : validate (depths 1 1) 1 1 (accepts 1 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_1_2 : validate (depths 1 2) 1 2 (accepts 1 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_1_3 : validate (depths 1 3) 1 3 (accepts 1 3)=true := by decide +kernel

end PentominoSpent
#print axioms PentominoSpent.checked_1_0
#print axioms PentominoSpent.checked_1_1
#print axioms PentominoSpent.checked_1_2
#print axioms PentominoSpent.checked_1_3
