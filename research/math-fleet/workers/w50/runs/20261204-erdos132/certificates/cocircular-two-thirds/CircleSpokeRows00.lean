import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order4 : certified ⟨4,5,2,3⟩ = true := by decide
#print axioms order4

theorem order5 : certified ⟨5,11,4,2⟩ = true := by decide
#print axioms order5

theorem order6 : certified ⟨6,7,3,4⟩ = true := by decide
#print axioms order6

theorem order7 : certified ⟨7,43,21,2⟩ = true := by decide
#print axioms order7

end Erdos132.CircleSpokeTable
