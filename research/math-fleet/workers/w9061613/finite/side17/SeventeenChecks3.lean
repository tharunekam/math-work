import SeventeenSearch
namespace PentominoSeventeen.Automatic

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_3_0 : verify 3 8 7 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_3_1 : verify 3 8 7 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_3_2 : verify 3 8 7 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_3_3 : verify 3 8 7 3=true := by decide +kernel

end PentominoSeventeen.Automatic
#print axioms PentominoSeventeen.Automatic.verified_3_0
#print axioms PentominoSeventeen.Automatic.verified_3_1
#print axioms PentominoSeventeen.Automatic.verified_3_2
#print axioms PentominoSeventeen.Automatic.verified_3_3
