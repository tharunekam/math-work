import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order45 : certified ⟨45,181,16,21⟩ = true := by decide
#print axioms order45

theorem order46 : certified ⟨46,139,8,22⟩ = true := by decide
#print axioms order46

theorem order47 : certified ⟨47,283,64,22⟩ = true := by decide
#print axioms order47

theorem order48 : certified ⟨48,97,25,23⟩ = true := by decide
#print axioms order48

end Erdos132.CircleSpokeTable
