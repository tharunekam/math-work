import SeventeenSearch
namespace PentominoSeventeen.Automatic

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_2_0 : verify 2 8 8 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_2_1 : verify 2 8 8 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_2_2 : verify 2 8 8 2=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem verified_2_3 : verify 2 8 8 3=true := by decide +kernel

end PentominoSeventeen.Automatic
#print axioms PentominoSeventeen.Automatic.verified_2_0
#print axioms PentominoSeventeen.Automatic.verified_2_1
#print axioms PentominoSeventeen.Automatic.verified_2_2
#print axioms PentominoSeventeen.Automatic.verified_2_3
