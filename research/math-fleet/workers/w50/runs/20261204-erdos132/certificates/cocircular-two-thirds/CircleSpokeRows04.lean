import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order20 : certified ⟨20,41,36,10⟩ = true := by decide
#print axioms order20

theorem order21 : certified ⟨21,43,9,10⟩ = true := by decide
#print axioms order21

theorem order22 : certified ⟨22,67,8,11⟩ = true := by decide
#print axioms order22

theorem order23 : certified ⟨23,47,4,10⟩ = true := by decide
#print axioms order23

end Erdos132.CircleSpokeTable
