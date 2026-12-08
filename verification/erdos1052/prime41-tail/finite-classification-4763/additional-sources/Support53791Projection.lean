import Support53791Prune

namespace Erdos1052.Support53791

def selector (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | p :: ps => 2 * selector f ps + (if f p then 1 else 0)

private theorem and_shift (a b : Nat) :
    (a &&& b)/2 = (a/2 &&& b/2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two, Nat.testBit_and]

private theorem and_odd (a b : Nat) :
    (a &&& b)%2 = 1 ↔ a%2 = 1 ∧ b%2 = 1 := by
  simp only [Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_and, Bool.and_eq_true]

/-- Decode the masked physical support by filtering its actual prime values. -/
theorem projection (ps : List Nat) (f : Nat → Bool) (actual : Nat) :
    smallPrimes ps (actual &&& selector f ps) = (smallPrimes ps actual).filter f := by
  induction ps generalizing actual with
  | nil => rfl
  | cons p ps ih =>
    have div : selector f (p::ps) / 2 = selector f ps := by
      cases hf : f p <;> simp only [selector, hf, Bool.false_eq_true, ↓reduceIte] <;> omega
    have odd : selector f (p::ps) % 2 = 1 ↔ f p = true := by
      rw [selector, Nat.mul_add_mod]
      cases f p <;> decide
    simp only [smallPrimes, and_odd, odd, and_shift, div, ih]
    cases hf : f p <;> by_cases ha : actual%2=1 <;> simp [hf, ha]

end Erdos1052.Support53791
