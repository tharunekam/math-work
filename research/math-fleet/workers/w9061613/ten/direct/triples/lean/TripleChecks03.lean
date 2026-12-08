import TripleCoordinates
namespace PentominoTripleTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row9 : rowOk 9=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row10 : rowOk 10=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row11 : rowOk 11=true := by decide +kernel

end PentominoTripleTable
