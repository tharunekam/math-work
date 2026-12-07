import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order36 : certified ⟨36,73,25,18⟩ = true := by decide
#print axioms order36

theorem order37 : certified ⟨37,149,16,18⟩ = true := by decide
#print axioms order37

theorem order38 : certified ⟨38,191,38,19⟩ = true := by decide
#print axioms order38

theorem order39 : certified ⟨39,157,81,18⟩ = true := by decide
#print axioms order39

end Erdos132.CircleSpokeTable
