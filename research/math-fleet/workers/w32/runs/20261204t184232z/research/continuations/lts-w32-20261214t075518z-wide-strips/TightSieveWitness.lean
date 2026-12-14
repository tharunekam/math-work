import Mathlib

namespace W32TightSieveWitness

def A : Finset (ℤ × ℤ) := {(-24,-30),(0,0),(1,0)}
def B : Finset (ℤ × ℤ) := {(-1,-1),(0,1),(39,27)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem exact_palette :
    A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
    (A.product B).image (fun z => sq z.1 z.2) =
      {1,3,703,793,1147,1197,3627} := by decide

theorem strict_vandermonde : (7*13*19*31*37 : ℕ) > 69*34*35 := by decide

theorem tight_radius : (69 : ℕ)^2 ≤ 4*1197 ∧ 4*1197 < 70^2 := by decide

end W32TightSieveWitness
