import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order12 : certified ⟨12,13,2,6⟩ = true := by decide
#print axioms order12

theorem order13 : certified ⟨13,53,16,6⟩ = true := by decide
#print axioms order13

theorem order14 : certified ⟨14,43,8,7⟩ = true := by decide
#print axioms order14

theorem order15 : certified ⟨15,31,9,6⟩ = true := by decide
#print axioms order15

end Erdos132.CircleSpokeTable
