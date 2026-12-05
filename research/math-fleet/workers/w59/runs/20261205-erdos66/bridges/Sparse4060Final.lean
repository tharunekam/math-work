import Sparse4060Chunk0000

open BooleanRowDual AdditiveCombinatorics
open Erdos66Certificates.SparseSubcube Erdos66Certificates.SparseDual
open Erdos66Certificates.FrozenRows

namespace Erdos66Certificates.Sparse4060

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every continuation preserving the donor below 4060 violates some target row. -/
theorem cannot_extend (A : Set ℕ) (hF : A ∩ Set.Iio 4060 = (frozen : Set ℕ)) :
    ¬ ∀ s : Col, dyadicRow (4060+s.val) (sumRep A (4060+s.val)) := by
  intro hrow
  obtain ⟨x,hx⟩ := feasible_of_extension frozen (by decide : 318 ≤ 4060) hF hrow
  apply n0
  refine ⟨x,?_,?_⟩
  · intro i
    have h := hx (offset i)
    simpa only [coeff_eq,old_eq,lo,hi] using h
  · intro k b e
    simp [fixedBits] at e

end Erdos66Certificates.Sparse4060

#print axioms Erdos66Certificates.Sparse4060.cannot_extend
