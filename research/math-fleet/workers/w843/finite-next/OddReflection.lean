prelude
import WeightedCover
import Init.Data.Nat.Div.Lemmas
import Init.Omega

namespace Fleet687.Weighted

/-- On the odd sites of an even interval, send a chosen class to its reflection. -/
def oddFlipAssignment (length : Nat) (a : Nat → Nat) (p : Nat) : Nat :=
  length - (a p % p)

private theorem reflected_remainder {length n p : Nat} (within : n ≤ length) :
    (length - n) % p = (length - (n % p)) % p := by
  have division := Nat.mod_add_div n p
  have split : length - (n % p) = (length - n) + p * (n / p) := by omega
  rw [split, Nat.add_mul_mod_self_left]

/-- After assigning the even class to 2, reflection preserves coverage of all sites. -/
theorem coversFromPrimes_oddFlip {spec : Spec} (two : 2 ∈ spec.primes)
    (evenLength : spec.length % 2 = 0) (a : Nat → Nat) (parity : a 2 % 2 = 0)
    (cover : CoversFromPrimes spec a) :
    CoversFromPrimes spec (oddFlipAssignment spec.length a) := by
  intro m _lower upper
  by_cases even : m % 2 = 0
  · refine ⟨2, two, ?_⟩
    change m % 2 = (spec.length - (a 2 % 2)) % 2
    simpa only [even, parity, Nat.sub_zero] using evenLength.symm
  · let n := spec.length - m
    have positive : 1 ≤ n := by dsimp [n]; omega
    have within : n ≤ spec.length := Nat.sub_le _ _
    obtain ⟨p, hp, hit⟩ := cover n positive within
    have back : spec.length - n = m := by dsimp [n]; omega
    have transfer := reflected_remainder (p := p) within
    rw [back, hit] at transfer
    exact ⟨p, hp, transfer⟩

/-- One parity-normalized profile certifies its reflected pair of 3- and 5-classes. -/
theorem blocked_of_oddFlip {spec : Spec} (two : 2 ∈ spec.primes)
    (evenLength : spec.length % 2 = 0) (b c : Nat)
    (partner : BlockedFromPrimes spec
      [(5, (spec.length - c) % 5), (3, (spec.length - b) % 3), (2, 0)]) :
    BlockedFromPrimes spec [(5, c), (3, b), (2, 0)] := by
  intro a agrees cover
  have h2 : a 2 % 2 = 0 := agrees (2, 0) (by simp)
  have h3 : a 3 % 3 = b := agrees (3, b) (by simp)
  have h5 : a 5 % 5 = c := agrees (5, c) (by simp)
  apply partner (oddFlipAssignment spec.length a) ?_ (coversFromPrimes_oddFlip two evenLength a h2 cover)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · change (spec.length - a 5 % 5) % 5 = (spec.length - c) % 5
    rw [h5]
  · change (spec.length - a 3 % 3) % 3 = (spec.length - b) % 3
    rw [h3]
  · change (spec.length - a 2 % 2) % 2 = 0
    simpa only [h2, Nat.sub_zero] using evenLength

end Fleet687.Weighted

#print axioms Fleet687.Weighted.coversFromPrimes_oddFlip
#print axioms Fleet687.Weighted.blocked_of_oddFlip
