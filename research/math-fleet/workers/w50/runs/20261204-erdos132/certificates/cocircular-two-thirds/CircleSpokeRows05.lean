import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order24 : certified ⟨24,73,52,12⟩ = true := by decide
#print axioms order24

theorem order25 : certified ⟨25,101,16,12⟩ = true := by decide
#print axioms order25

theorem order26 : certified ⟨26,53,4,13⟩ = true := by decide
#print axioms order26

theorem order27 : certified ⟨27,109,81,12⟩ = true := by decide
#print axioms order27

end Erdos132.CircleSpokeTable
