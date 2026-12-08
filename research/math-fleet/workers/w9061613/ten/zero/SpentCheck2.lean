import SpentMasks
namespace PentominoSpent

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_0 : validate (depths 2 0) 2 0 (accepts 2 0)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_1 : validate (depths 2 1) 2 1 (accepts 2 1)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_2 : validate (depths 2 2) 2 2 (accepts 2 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_3 : validate (depths 2 3) 2 3 (accepts 2 3)=true := by decide +kernel

end PentominoSpent
#print axioms PentominoSpent.checked_2_0
#print axioms PentominoSpent.checked_2_1
#print axioms PentominoSpent.checked_2_2
#print axioms PentominoSpent.checked_2_3
