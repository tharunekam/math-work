import SeventeenSearch
namespace PentominoSeventeen.Automatic

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_1_0 : verify 1 7 8 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_1_1 : verify 1 7 8 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_1_2 : verify 1 7 8 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_1_3 : verify 1 7 8 3=true := by decide +kernel

end PentominoSeventeen.Automatic
#print axioms PentominoSeventeen.Automatic.verified_1_0
#print axioms PentominoSeventeen.Automatic.verified_1_1
#print axioms PentominoSeventeen.Automatic.verified_1_2
#print axioms PentominoSeventeen.Automatic.verified_1_3
