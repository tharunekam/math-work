import InnerSectorSearch
import TwentyNinePotential
namespace PentominoTwentyNine
open PentominoSeventeen
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_2 : Inner.verify 14 14 2 90 (condition 2 2)=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem checked_2_3 : Inner.verify 14 14 3 90 (condition 2 3)=true := by decide +kernel

end PentominoTwentyNine
#print axioms PentominoTwentyNine.checked_2_2
#print axioms PentominoTwentyNine.checked_2_3
