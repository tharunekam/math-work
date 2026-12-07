module
prelude
public import FiveData
@[expose] public section
namespace Erdos28.FiveRows
set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem lastRow : validRow 328 = true := by decide
#print axioms lastRow
end Erdos28.FiveRows
