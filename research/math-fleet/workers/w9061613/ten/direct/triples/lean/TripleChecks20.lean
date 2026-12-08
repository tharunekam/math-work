import TripleCoordinates
namespace PentominoTripleTable

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row60 : rowOk 60=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row61 : rowOk 61=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem row62 : rowOk 62=true := by decide +kernel

end PentominoTripleTable
