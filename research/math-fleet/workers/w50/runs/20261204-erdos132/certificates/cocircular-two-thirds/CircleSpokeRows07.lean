import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order32 : certified ⟨32,97,28,16⟩ = true := by decide
#print axioms order32

theorem order33 : certified ⟨33,67,4,16⟩ = true := by decide
#print axioms order33

theorem order34 : certified ⟨34,103,27,17⟩ = true := by decide
#print axioms order34

theorem order35 : certified ⟨35,71,4,16⟩ = true := by decide
#print axioms order35

end Erdos132.CircleSpokeTable
