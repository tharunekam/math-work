module
prelude
public import ColumnData
@[expose] public section
namespace Erdos28.H4Certificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem oneRow : rowTest 328 = true := by decide
#print axioms oneRow
end Erdos28.H4Certificate
