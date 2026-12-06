prelude
import OddReflection

/-! Reflect any partial residue assignment containing the even class modulo two. -/

namespace Fleet687.Weighted

/-- The forbidden class of a prime after reflecting the odd sites in an even interval. -/
def reflectedClass (length : Nat) (assignment : Nat × Nat) : Nat × Nat :=
  (assignment.1, (length - assignment.2) % assignment.1)

/-- A contradiction for the reflected list gives a contradiction for the original
list. This applies at every depth of a residue tree and permits repeated primes
or an empty class of assignments. -/
theorem blocked_of_reflected_prefix {spec : Spec} (two : 2 ∈ spec.primes)
    (evenLength : spec.length % 2 = 0) {fixed : Profile} (parity : (2, 0) ∈ fixed)
    (partner : BlockedFromPrimes spec (fixed.map (reflectedClass spec.length))) :
    BlockedFromPrimes spec fixed := by
  intro a agrees cover
  have h2 : a 2 % 2 = 0 := agrees (2, 0) parity
  apply partner (oddFlipAssignment spec.length a) ?_ (coversFromPrimes_oddFlip two evenLength a h2 cover)
  intro z hz
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
  change (spec.length - (a u.1 % u.1)) % u.1 = (spec.length - u.2) % u.1
  rw [agrees u hu]

end Fleet687.Weighted

#print axioms Fleet687.Weighted.blocked_of_reflected_prefix
