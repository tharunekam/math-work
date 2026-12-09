import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

namespace A154258.MaximumCommonPrime.Positive

/-- Progression lengths for which every input is odd and uses the same odd prime. -/
def oddInputLengths (p : ℕ) : Set ℕ :=
  {n | ∃ x d : ℕ, 0 < d ∧ ∀ i : Fin n, Odd (x+i.val*d) ∧ ∃ s t : ℕ,
    p.Prime ∧ Odd p ∧ 1<s ∧ 1<t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      p+Nat.fib s+Nat.fib t^2=x+i.val*d}

/-- Six odd inputs have common prime `p` and step 144. Both Fibonacci values are odd in each row. -/
theorem six_odd_inputs (p : ℕ) (prime : p.Prime) (odd : Odd p) :
    6 ∈ oddInputLengths p := by
  refine ⟨p+98,144,by decide,?_⟩
  intro i
  constructor
  · obtain ⟨k,hk⟩ := odd
    exact ⟨k+49+i.val*72,by omega⟩
  · have offsets : ∃ s t : ℕ, 1<s ∧ 1<t ∧ Odd (Nat.fib s) ∧ Odd (Nat.fib t) ∧
        Nat.fib s+Nat.fib t^2=98+i.val*144 := by
      fin_cases i
      · exact ⟨11,4,by decide⟩
      · exact ⟨13,4,by decide⟩
      · exact ⟨14,4,by decide⟩
      · exact ⟨11,8,by decide⟩
      · exact ⟨13,8,by decide⟩
      · exact ⟨14,8,by decide⟩
    obtain ⟨s,t,hs,ht,os,_,eq⟩ := offsets
    exact ⟨s,t,prime,odd,hs,ht,Or.inl os,by omega⟩

#print axioms six_odd_inputs
end A154258.MaximumCommonPrime.Positive
