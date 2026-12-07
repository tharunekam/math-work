import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order44 : certified ⟨44,89,9,22⟩ = true := by decide
#print axioms order44

end Erdos132.CircleSpokeTable
