import SixInfiniteFamilies

namespace A154258.MaximumCommonPrime

open A154258.SeparatedProgressions

private theorem fib_mod_two_period (k a : ℕ) : Nat.fib (3*k+a)%2 = Nat.fib a%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let u := 3*k+a
    have recurrence : Nat.fib (u+3)=Nat.fib u*1+Nat.fib (u+1)*2 := Nat.fib_add u 2
    have period : Nat.fib (u+3)%2=Nat.fib u%2 := by omega
    rw [show 3*(k+1)+a=(3*k+a)+3 by omega]
    exact period.trans ih

/-- Every fixed odd prime has six-term progressions of odd inputs with arbitrarily large step. -/
theorem unbounded_genuine_odd_six (p L : ℕ) (prime : p.Prime) (odd : Odd p) :
    ∃ x d : ℕ, L < d ∧ ∀ i : Fin 6, Odd (x+i.val*d) ∧ Witness (x+i.val*d) p := by
  refine ⟨p+start 1 L,step 1 L,?_,?_⟩
  · change L < Nat.fib (6*L+12)
    have lower : 6*L+12 ≤ Nat.fib (6*L+12) := Nat.le_fib_self (by omega)
    omega
  · intro i
    refine ⟨?_,six_genuine 1 L p prime odd i⟩
    change Odd (p + (Nat.fib (6*L+11) + Nat.fib (3*L+4)^2) + i.val*Nat.fib (6*L+12))
    have sixPeriod (a : ℕ) : Nat.fib (6*L+a)%2 = Nat.fib a%2 := by
      rw [show 6*L = 3*(2*L) by omega]
      exact fib_mod_two_period (2*L) a
    have first : Odd (Nat.fib (6*L+11)) :=
      Nat.odd_iff.mpr ((sixPeriod 11).trans (by decide))
    have second : Odd (Nat.fib (3*L+4)) :=
      Nat.odd_iff.mpr ((fib_mod_two_period L 4).trans (by decide))
    have evenStep : Even (Nat.fib (6*L+12)) :=
      Nat.not_odd_iff_even.mp (Nat.not_odd_iff.mpr ((sixPeriod 12).trans (by decide)))
    exact (odd.add_even (first.add_odd second.pow)).add_even (evenStep.mul_left _)

#print axioms unbounded_genuine_odd_six

end A154258.MaximumCommonPrime
