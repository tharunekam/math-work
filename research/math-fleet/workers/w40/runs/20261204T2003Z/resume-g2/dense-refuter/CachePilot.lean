import CachedRows
namespace W40GuardedRows
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
def sample : Page 10000 128 := by
  refine ⟨?value, ?check⟩
  case check =>
    conv => lhs; reduce
end W40GuardedRows
#print axioms W40GuardedRows.sample
