import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order49 : certified ⟨49,197,16,23⟩ = true := by decide
#print axioms order49

theorem order50 : certified ⟨50,151,27,24⟩ = true := by decide
#print axioms order50

theorem order51 : certified ⟨51,103,4,24⟩ = true := by decide
#print axioms order51

end Erdos132.CircleSpokeTable
