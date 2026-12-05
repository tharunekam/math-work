import DisjointInitial
import GlobalInitial

namespace W40DisjointInitial

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem exact_global_seed : normalized = W40TrieGlobalInitial.normalized.val := by rfl

end W40DisjointInitial
#print axioms W40DisjointInitial.exact_global_seed
