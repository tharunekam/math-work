prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas
import Init.Data.List.Nat.Range
import OrderedCollision
import PrimeProductCover
import WeightDomain

namespace WheelWeighted73

private theorem odd_mem {p : Nat} (bound : p ≤ 73) (prime : WheelPrimeProduct.PrimeTrial p)
    (other : p ≠ 2) : p ∈ oddPrimes := by
  have enumeration : (List.range 74).filter
      (fun d => decide (d ≠ 2) && Wheel71.trialPrime d) = oddPrimes := by decide
  rw [← enumeration]
  apply List.mem_filter.mpr
  have hp := (Wheel71.trial_prime_iff p).mpr prime
  exact ⟨List.mem_range.mpr (by omega), by simp [other,hp]⟩

private theorem half_class {p n a e : Nat} (odd : p % 2 = 1) (sub : e ≤ 2*n)
    (congruent : (2*n-e)%p = a%p) :
    n%p = (((p+1)/2)*(a+e))%p := by
  have restored : (2*n-e)+e = 2*n := by omega
  have doubled : (2*n)%p = (a+e)%p := by
    calc
      (2*n)%p = ((2*n-e)+e)%p := congrArg (fun z => z%p) restored.symm
      _ = (a+e)%p := by rw [Nat.add_mod, congruent, ← Nat.add_mod]
  have multiplied : (((p+1)/2)*(2*n))%p = (((p+1)/2)*(a+e))%p := by
    rw [Nat.mul_mod, doubled, ← Nat.mul_mod]
  have inverse : (p+1)/2*2 = p+1 := by omega
  rw [← Nat.mul_assoc, inverse, Nat.add_mul, Nat.one_mul] at multiplied
  simpa using multiplied

/-- An arbitrary covering of 190 integers would cover all 95 positions of
    the other parity with one transformed class at each odd prime. -/
theorem no_190_from_odd (noOdd : ∀ a : Nat → Nat, ¬Covered a) :
    ¬ (∃ b : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 190 →
        ∃ p, p ≤ 73 ∧ WheelPrimeProduct.PrimeTrial p ∧ m%p=b p%p) := by
  rintro ⟨b,cover⟩
  let e : Nat := if b 2%2=0 then 1 else 0
  have small : e ≤ 1 := by dsimp [e]; split <;> omega
  let a := fun p : Nat => ((p+1)/2)*(b p+e)
  apply noOdd a
  intro i lo hi
  let m := 2*i-e
  have notTwo : m%2 ≠ b 2%2 := by
    dsimp [m,e]
    split <;> omega
  obtain ⟨p,bound,prime,cls⟩ := cover m (by dsimp [m]; omega) (by dsimp [m]; omega)
  have other : p ≠ 2 := by
    rintro rfl
    exact notTwo cls
  have member := odd_mem bound prime other
  have allOdd : oddPrimes.all (fun x => decide (x%2=1)) = true := by decide
  have odd : p%2=1 := of_decide_eq_true (List.all_eq_true.mp allOdd p member)
  exact ⟨p, member, half_class odd (by omega) cls⟩

#print axioms no_190_from_odd

end WheelWeighted73
