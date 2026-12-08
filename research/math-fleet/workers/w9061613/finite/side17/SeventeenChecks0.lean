import SeventeenSearch
namespace PentominoSeventeen.Automatic

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_0_0 : verify 0 7 7 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_0_1 : verify 0 7 7 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_0_2 : verify 0 7 7 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_0_3 : verify 0 7 7 3=true := by decide +kernel

end PentominoSeventeen.Automatic
#print axioms PentominoSeventeen.Automatic.verified_0_0
#print axioms PentominoSeventeen.Automatic.verified_0_1
#print axioms PentominoSeventeen.Automatic.verified_0_2
#print axioms PentominoSeventeen.Automatic.verified_0_3
