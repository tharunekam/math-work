import TripleCoordinates
namespace PentominoTripleTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row12 : rowOk 12=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row13 : rowOk 13=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row14 : rowOk 14=true := by decide +kernel

end PentominoTripleTable
