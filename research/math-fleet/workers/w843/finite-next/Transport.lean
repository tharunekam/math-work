prelude
import WeightedCover
import Init.Omega

/-! Transfer a finite primorial-cover obstruction along an explicitly checked map of sites and residues. -/

namespace Fleet687.Weighted

/-- A site of the source is either already covered by its fixed profile, or it
maps into the target interval with every prime residue pulled back correctly. -/
def TransportOK (spec : Spec) (source target : Profile)
    (move : Nat → Nat) (back : Nat → Nat → Nat) : Bool :=
  decide (
    (∀ z ∈ source, ∃ w ∈ target,
      z.1 = w.1 ∧ back z.1 w.2 % z.1 = z.2) ∧
    (∀ n ∈ List.range (spec.length + 1), 1 ≤ n →
      (∃ z ∈ source, z.1 ∈ spec.primes ∧ n % z.1 = z.2) ∨
      (1 ≤ move n ∧ move n ≤ spec.length ∧
        ∀ p ∈ spec.primes, n % p = back p (move n % p) % p)))

/-- Pull a putative target cover back to the source, then use the source obstruction. -/
theorem blocked_of_transport {spec : Spec} {source target : Profile}
    {move : Nat → Nat} {back : Nat → Nat → Nat}
    (ok : TransportOK spec source target move back = true)
    (blocked : BlockedFromPrimes spec source) : BlockedFromPrimes spec target := by
  obtain ⟨profile, sites⟩ := of_decide_eq_true ok
  intro a targetAgrees cover
  let pulled : Nat → Nat := fun p => back p (a p % p)
  have sourceAgrees : Agrees pulled source := by
    intro z hz
    obtain ⟨w, hw, modulus, residue⟩ := profile z hz
    have equal : a z.1 % z.1 = w.2 := by
      simpa only [modulus] using targetAgrees w hw
    change back z.1 (a z.1 % z.1) % z.1 = z.2
    rw [equal]
    exact residue
  apply blocked pulled sourceAgrees
  intro n lo hi
  have member : n ∈ List.range (spec.length + 1) := List.mem_range.mpr (by omega)
  rcases sites n member lo with ⟨z, hz, hp, hit⟩ | ⟨pos, within, transform⟩
  · exact ⟨z.1, hp, hit.trans (sourceAgrees z hz).symm⟩
  · obtain ⟨p, hp, hit⟩ := cover (move n) pos within
    refine ⟨p, hp, ?_⟩
    change n % p = back p (a p % p) % p
    rw [← hit]
    exact transform p hp

end Fleet687.Weighted

#print axioms Fleet687.Weighted.blocked_of_transport
