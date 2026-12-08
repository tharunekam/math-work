prelude
import Support26407PackingRemainder
import Support26407PackingMembership
import Support26407PackingRows

namespace Support26407PackingPhysical
open Support26407DirectMasks Support26407PhysicalMask Support26407PackingRows
open Support26407PackingMass Force8191Euler

/-- The membership mask and its complementary support both come from V.
The only row-specific external estimate is the scaled cost of the actual
ordinary primes outside its core. -/
theorem physical_candidates (a : Arm) {u v D : Nat}
    (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (V : List Nat) (pos : ∀ q ∈ V, 0 < q) (base : anchors a ⊆ V)
    (child : ∀ p ∈ V, ∀ q, Repeated41TailRows.PrimeDivisors q →
      q ≠ 2 → q ≠ 41 → q ∣ p+1 → q ∈ V)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (hD : 0 < D) (cost : Nat → Nat)
    (cover : ∀ p ∈ remainder V (core a (actual a V)), L*D ≤ p*cost p)
    (total : mass cost (remainder V (core a (actual a V))) ≤ upper a (actual a V)*D) :
    actual a V ∈ candidates a := by
  have floorPos : 0 < exceptionalFloor := by decide +kernel
  obtain ⟨row, eq⟩ := physical_row a (Nat.lt_of_lt_of_le floorPos hu)
    (Nat.lt_of_lt_of_le floorPos hv) V pos base child balance
  obtain ⟨nd,inc⟩ := actual_fields a V base
  exact candidates_of_mass a (actual a V) row hu hv V _ pos (split V _ nd inc) hD cost cover total balance

#print axioms physical_candidates
end Support26407PackingPhysical
