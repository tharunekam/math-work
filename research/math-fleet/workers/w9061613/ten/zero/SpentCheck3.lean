import SpentMasks
namespace PentominoSpent

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_0 : validate (depths 3 0) 3 0 (accepts 3 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_1 : validate (depths 3 1) 3 1 (accepts 3 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_2 : validate (depths 3 2) 3 2 (accepts 3 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_3 : validate (depths 3 3) 3 3 (accepts 3 3)=true := by decide +kernel

end PentominoSpent
#print axioms PentominoSpent.checked_3_0
#print axioms PentominoSpent.checked_3_1
#print axioms PentominoSpent.checked_3_2
#print axioms PentominoSpent.checked_3_3
