import NineThreeRare
import TriangularRareExamples

namespace Erdos132.NineThreeRare
open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

theorem sharp :
    (∀A : Finset Plane,A.card=9 → 3≤(rareDistances A).card) ∧
    (∃A : Finset Plane,A.card=9 ∧ (rareDistances A).card=3) :=
  ⟨lower,TriangularRareExamples.witnesses.1⟩

end Erdos132.NineThreeRare
#print axioms Erdos132.NineThreeRare.sharp
