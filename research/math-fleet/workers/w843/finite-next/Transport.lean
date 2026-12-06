prelude
import WeightedCover
import Init.Omega

/-! Transfer a finite primorial-cover obstruction along an explicitly checked map of sites and residues. -/

namespace Fleet687.Weighted

/-- A site of the source is either already covered by its fixed profile, or it
maps into the target interval with every prime residue pulled back correctly. -/
def TransportOK (spec : Spec) (source target : Profile)
    (move : Nat → Nat) (back : Nat → Nat → Nat) : Bool :=
  source.all (fun z => target.any (fun w =>
    decide (z.1 = w.1 ∧ back z.1 w.2 % z.1 = z.2))) &&
  (List.range (spec.length + 1)).all (fun n =>
    decide (n = 0) ||
      (source.any (fun z => decide (z.1 ∈ spec.primes ∧ n % z.1 = z.2)) ||
        (decide (1 ≤ move n) && (decide (move n ≤ spec.length) &&
          spec.primes.all (fun p => decide (n % p = back p (move n % p) % p))))))

/-- Pull a putative target cover back to the source, then use the source obstruction. -/
theorem blocked_of_transport {spec : Spec} {source target : Profile}
    {move : Nat → Nat} {back : Nat → Nat → Nat}
    (ok : TransportOK spec source target move back = true)
    (blocked : BlockedFromPrimes spec source) : BlockedFromPrimes spec target := by
  simp only [TransportOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq] at ok
  obtain ⟨profile, sites⟩ := ok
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
  rcases sites n member with zero | ⟨z, hz, hp, hit⟩ | ⟨pos, within, transform⟩
  · omega
  · exact ⟨z.1, hp, hit.trans (sourceAgrees z hz).symm⟩
  · obtain ⟨p, hp, hit⟩ := cover (move n) pos within
    refine ⟨p, hp, ?_⟩
    change n % p = back p (a p % p) % p
    rw [← hit]
    exact transform p hp

end Fleet687.Weighted

#print axioms Fleet687.Weighted.blocked_of_transport
