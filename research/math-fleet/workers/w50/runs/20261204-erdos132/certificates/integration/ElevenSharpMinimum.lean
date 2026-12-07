import ElevenTwoRare
import LatticeRareExamples

namespace Erdos132.ElevenPoints
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (minRareCount rareDistances)

/-- The lower bound is attained on the explicit triangular-lattice eleven-site set. -/
theorem minimum : minRareCount 11=2 := by
  apply le_antisymm LatticeRareExamples.upper_bounds.1
  let values : Set ℕ := {k | ∃ A : Finset Plane, A.card=11 ∧ (rareDistances A).card=k}
  change 2≤sInf values
  have attained : 2∈values :=
    ⟨LatticeRareExamples.physical LatticeRareExamples.eleven,LatticeRareExamples.exact_counts.1⟩
  apply le_csInf ⟨2,attained⟩
  rintro k ⟨A,size,rfl⟩
  exact two_rare A size

end Erdos132.ElevenPoints
#print axioms Erdos132.ElevenPoints.minimum
