import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order16 : certified ⟨16,97,8,8⟩ = true := by decide
#print axioms order16

theorem order17 : certified ⟨17,103,64,8⟩ = true := by decide
#print axioms order17

theorem order18 : certified ⟨18,37,4,9⟩ = true := by decide
#print axioms order18

theorem order19 : certified ⟨19,191,69,8⟩ = true := by decide
#print axioms order19

end Erdos132.CircleSpokeTable
