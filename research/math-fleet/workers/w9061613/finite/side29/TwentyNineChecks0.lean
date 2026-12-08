import InnerSectorSearch
import TwentyNinePotential
namespace PentominoTwentyNine
open PentominoSeventeen
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_2 : Inner.verify 13 13 2 90 (condition 0 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_0_3 : Inner.verify 13 13 3 90 (condition 0 3)=true := by decide +kernel

end PentominoTwentyNine
#print axioms PentominoTwentyNine.checked_0_2
#print axioms PentominoTwentyNine.checked_0_3
