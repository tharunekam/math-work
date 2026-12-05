module

public import DepthFourteen
public import FormalConjectures.ErdosProblems.«41»

@[expose] public section

namespace Erdos41.DepthFourteen

/-- The certificate for the minimizing row entails the exact upstream multiset
condition, including triples with repeated summands. -/
theorem upstream_row_condition : NtupleCondition {n : ℕ | n ∈ row} 3 := by
  intro I J hI hJ hi hj hs
  obtain ⟨a,b,c,rfl⟩ := Multiset.card_eq_three.mp hi
  obtain ⟨d,e,f,rfl⟩ := Multiset.card_eq_three.mp hj
  have hp := triple_unique (hI a (by simp)) (hI b (by simp)) (hI c (by simp))
    (hJ d (by simp)) (hJ e (by simp)) (hJ f (by simp))
    (by simpa [add_assoc] using hs)
  exact Multiset.coe_eq_coe.mpr hp

#print axioms upstream_row_condition

end Erdos41.DepthFourteen
