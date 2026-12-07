import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order40 : certified ⟨40,241,41,20⟩ = true := by decide
#print axioms order40

theorem order41 : certified ⟨41,83,4,20⟩ = true := by decide
#print axioms order41

theorem order42 : certified ⟨42,127,27,21⟩ = true := by decide
#print axioms order42

theorem order43 : certified ⟨43,173,16,20⟩ = true := by decide
#print axioms order43

end Erdos132.CircleSpokeTable
