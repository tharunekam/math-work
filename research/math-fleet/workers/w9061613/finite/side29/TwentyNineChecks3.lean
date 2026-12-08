import InnerSectorSearch
import TwentyNinePotential
namespace PentominoTwentyNine
open PentominoSeventeen
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_2 : Inner.verify 14 13 2 90 (condition 3 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_3_3 : Inner.verify 14 13 3 90 (condition 3 3)=true := by decide +kernel

end PentominoTwentyNine
#print axioms PentominoTwentyNine.checked_3_2
#print axioms PentominoTwentyNine.checked_3_3
