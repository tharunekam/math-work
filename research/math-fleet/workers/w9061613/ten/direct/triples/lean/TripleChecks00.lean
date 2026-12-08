import TripleCoordinates
namespace PentominoTripleTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row0 : rowOk 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row1 : rowOk 1=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row2 : rowOk 2=true := by decide +kernel

end PentominoTripleTable
