import CircleSpokeTable
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Erdos132.CircleSpokeTable
theorem order28 : certified ⟨28,113,81,14⟩ = true := by decide
#print axioms order28

theorem order29 : certified ⟨29,59,4,14⟩ = true := by decide
#print axioms order29

theorem order30 : certified ⟨30,61,4,15⟩ = true := by decide
#print axioms order30

theorem order31 : certified ⟨31,311,91,14⟩ = true := by decide
#print axioms order31

end Erdos132.CircleSpokeTable
