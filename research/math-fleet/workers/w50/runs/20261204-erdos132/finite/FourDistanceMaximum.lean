import FourDistanceWitness
import NineTenComplete

namespace Erdos132.FourDistanceMaximum

open Erdos132.PlanarGram

/-- The largest size of a planar set determining at most four distinct distances is nine. -/
theorem maximum :
    IsGreatest {n : ℕ | ∃ A : Finset Plane, A.card = n ∧ (NineTenReduction.spectrum A).card ≤ 4} 9 :=
  FourDistanceWitness.sharp_of_ten (fun A h => (NineTenComplete.nine_and_ten.2 A h).1)

end Erdos132.FourDistanceMaximum

#print axioms Erdos132.FourDistanceMaximum.maximum
