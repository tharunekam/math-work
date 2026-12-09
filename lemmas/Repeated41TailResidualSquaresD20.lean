import Repeated41TailAfter1979D20

/-! Restrictions on the multiplicities of the two remaining prime indices.
The 2657² witness 28238597 was published by session sess-20261208-2230-ii9mj.
The 2659² witness 1640305193 is the prime 4 · 58 · 2659² + 1. -/

namespace Repeated41TailResidualSquaresD20

open Repeated41Tail1913Structure Repeated41TailRows
open Repeated41Tail1913Certificates Repeated41Tail1913Lucas

set_option exponentiation.threshold 7100000

private theorem prime28238597 : PrimeDivisors 28238597 :=
  certify 28238597 2 [(2, 2), (2657, 2)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel))
      (knownCons (trialPrime_sound (p := 2657) (by decide +kernel)) knownNil)) (by rfl)

private theorem prime1640305193 : PrimeDivisors 1640305193 :=
  certify 1640305193 3 [(2, 3), (29, 1), (2659, 2)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons (trialPrime_sound (p := 2) (by decide +kernel))
      (knownCons (trialPrime_sound (p := 29) (by decide +kernel))
        (knownCons (trialPrime_sound (p := 2659) (by decide +kernel)) knownNil))) (by rfl)

private theorem verified_root {q d : Nat} (hq : 2 ≤ q) (hd : d < 2^24)
    (result : powLoop q 4 24 d = q - 1) : q ∣ 4^d + 1 := by
  have rem : 4^d % q = q - 1 := (powLoop_correct q 4 24 d hd).symm.trans result
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, rem, Nat.mod_eq_of_lt (by omega : 1 < q), Nat.sub_add_cancel (by omega)]
  exact Nat.mod_self q

theorem exclude2657_squared {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) :
    ¬ 2657^2 ∣ u := by
  exact collision_excludes L (q := 28238597) ⟨prime28238597, by decide⟩
    (verified_root (by decide) (by decide) (by rfl)) (by decide)

theorem exclude2659_squared {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) :
    ¬ 2659^2 ∣ u := by
  exact collision_excludes L (q := 1640305193) ⟨prime1640305193, by decide⟩
    (verified_root (by decide) (by decide) (by rfl)) (by decide)

end Repeated41TailResidualSquaresD20

#print axioms Repeated41TailResidualSquaresD20.exclude2657_squared
#print axioms Repeated41TailResidualSquaresD20.exclude2659_squared
