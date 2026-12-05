import PlanarMask2
import PlanarMask3
import PlanarMask4
import PlanarMask5
import PlanarMask6
import PlanarSound
import PlanarWitness
namespace W386Planar

private theorem completeChecks : Checks := ⟨pairOK,threeOK,fourOK,fiveOK,noNegativeSix⟩

/-- Removing any one vertex from any of the three sixteen-position sign patterns allows
    an explicit fifteen-point signotope with a negative five-set and none of the finite outcomes. -/
theorem deletion_boundaries (k : Fin 3) (d : Fin 16) : ∃ g : Coloring,
    FixedSigns g k d ∧ Packet g ∧ (∃ a b c d e, NegativeFive g a b c d e) ∧ ¬ Outcome g := by
  let i := index k d
  exact ⟨model i,allSigns k d,packet completeChecks i,hasNegativeFive i,avoids completeChecks i⟩
end W386Planar
