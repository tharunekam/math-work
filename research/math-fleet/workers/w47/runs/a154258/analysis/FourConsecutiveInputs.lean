import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace A154258.CommonPrime

def Witness (n p : Nat) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ s t : Nat, 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

theorem square_center (k : Nat) :
    Nat.fib (2*k+2) + Nat.fib k ^ 2 = Nat.fib (k+2)^2 := by
  rw [Nat.fib_two_mul_add_two, Nat.fib_add_two]
  ring

private theorem plus_three (i : Nat) :
    Nat.fib (i+3) = Nat.fib i + 2 * Nat.fib (i+1) := by
  rw [show i+3 = (i+1)+2 by omega, Nat.fib_add_two, show i+1+1=i+2 by omega,
    Nat.fib_add_two]
  omega

theorem odd_three_mul_add_two (m : Nat) : Odd (Nat.fib (3*m+2)) := by
  induction m with
  | zero => exact (by decide +kernel : Odd (Nat.fib 2))
  | succ m ih =>
    rcases ih with ⟨j,hj⟩
    refine ⟨j + Nat.fib (3*m+2+1), ?_⟩
    rw [show 3*(m+1)+2=(3*m+2)+3 by omega, plus_three]
    omega

theorem four_from_square {p k : Nat} (prime : p.Prime) (odd : Odd p) (hk : 1<k)
    (ht : Odd (Nat.fib (k+2))) (center : Odd (Nat.fib (2*k+2)) ∨ Odd (Nat.fib k)) :
    ∀ d ≤ 3, Witness (p + Nat.fib (k+2)^2 + d) p := by
  intro d hd
  refine ⟨prime,odd,?_⟩
  interval_cases d
  · exact ⟨2*k+2,k,by omega,hk,center,by have eqn := square_center k; omega⟩
  · exact ⟨2,k+2,by decide,by omega,Or.inr ht,by
      have v : Nat.fib 2 = 1 := by decide
      omega⟩
  · exact ⟨3,k+2,by decide,by omega,Or.inr ht,by
      have v : Nat.fib 3 = 2 := by decide
      omega⟩
  · exact ⟨4,k+2,by decide,by omega,Or.inr ht,by
      have v : Nat.fib 4 = 3 := by decide
      omega⟩

theorem four_periodic (m p : Nat) (prime : p.Prime) (odd : Odd p) :
    ∀ d ≤ 3, Witness (p + Nat.fib (3*(m+1)+2)^2 + d) p := by
  apply four_from_square prime odd (by omega) (odd_three_mul_add_two (m+1))
  left
  simpa only [show 2*(3*(m+1))+2=3*(2*(m+1))+2 by omega] using
    odd_three_mul_add_two (2*(m+1))

theorem prime_interval_1856 (p : Nat) (lo : 1831 ≤ p) (hi : p ≤ 1859) :
    p.Prime ↔ p=1831 ∨ p=1847 := by
  interval_cases p <;> norm_num

theorem four_share_two_predecessors (d : Nat) (hd : d ≤ 3) :
    Witness (1856+d) 1831 ∧ Witness (1856+d) 1847 := by
  constructor
  · have H := four_from_square (p := 1831) (k := 3) (by norm_num) (by decide +kernel)
      (by decide) (by decide +kernel) (Or.inl (by decide +kernel)) d hd
    exact H
  · have H := four_from_square (p := 1847) (k := 2) (by norm_num) (by decide +kernel)
      (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) d hd
    exact H

end A154258.CommonPrime

#print axioms A154258.CommonPrime.square_center
#print axioms A154258.CommonPrime.odd_three_mul_add_two
#print axioms A154258.CommonPrime.four_from_square
#print axioms A154258.CommonPrime.four_periodic
#print axioms A154258.CommonPrime.prime_interval_1856
#print axioms A154258.CommonPrime.four_share_two_predecessors
