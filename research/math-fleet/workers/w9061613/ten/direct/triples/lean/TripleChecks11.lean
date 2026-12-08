import TripleCoordinates
namespace PentominoTripleTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row33 : rowOk 33=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row34 : rowOk 34=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row35 : rowOk 35=true := by decide +kernel

end PentominoTripleTable
