import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order8 : certified ⟨8,17,9,4⟩ = true := by decide
#print axioms order8

theorem order9 : certified ⟨9,19,4,4⟩ = true := by decide
#print axioms order9

theorem order10 : certified ⟨10,31,27,5⟩ = true := by decide
#print axioms order10

theorem order11 : certified ⟨11,67,64,4⟩ = true := by decide
#print axioms order11

end Erdos132.CircleSpokeTable
