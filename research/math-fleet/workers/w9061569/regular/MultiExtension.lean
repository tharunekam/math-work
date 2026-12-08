import Mathlib

namespace Erdos552

/-- Counting the total degree after adjoining independent new vertices. -/
theorem multi_extension_budget (D N m F I : ℤ)
    (h : D*N-F+2*I ≤ D*(N+m)-D) :
    2*I ≤ D*(m-1)+F := by
  linarith [show D*(N+m)-D = D*N+D*(m-1) by ring]

/-- Combining the extension bound with deletion and rank support budgets. -/
theorem multi_extension_rank_budget (D m F b I w l R : ℤ)
    (hI : b-w-l*R ≤ I)
    (hExt : 2*I ≤ D*(m-1)+F) :
    2*b-D*(m-1)-F ≤ 2*w+2*l*R := by
  linarith

/-- The extension gap remains positive when extra deficits are small. -/
theorem multi_extension_deficit_gap (D m F b e u E : ℝ)
    (hF : m*D-E ≤ F) (hb : F-2*e-u ≤ b)
    (he : 8*e ≤ D) :
    D/2-E-2*u ≤ 2*b-D*(m-1)-F := by
  linarith

end Erdos552

#print axioms Erdos552.multi_extension_budget
#print axioms Erdos552.multi_extension_rank_budget
#print axioms Erdos552.multi_extension_deficit_gap
