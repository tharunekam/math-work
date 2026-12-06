module

prelude
public import CoreDirectCoprimeRows
public import Mathlib.Data.Nat.Fib.Basic
import Init.RCases

@[expose] public section

set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

theorem fibPair_mathlib (n : Nat) : fibPair n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((fibPair n).2, (fibPair n).1 + (fibPair n).2) =
      (Nat.fib (n+1), Nat.fib (n+2))
    rw [ih, Nat.fib_add_two]

theorem fib_mathlib (n : Nat) : fib n = Nat.fib n := congrArg Prod.fst (fibPair_mathlib n)

theorem eligible_mathlib {h : Nat} : Eligible h ↔
    ∃ s t : Nat, 1<s ∧ 1<t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      Nat.fib s + Nat.fib t ^ 2 = h := by
  have parity (x : Nat) : x%2=1 ↔ Odd x := by
    constructor
    · intro m
      exact ⟨x/2, by omega⟩
    · rintro ⟨k,hk⟩
      omega
  simpa only [Eligible, fib_mathlib, parity]

abbrev MathlibCandidate (k limit n : Nat) : Prop :=
  ∃ w : Fin k → Nat,
    (∀ i, (∃ s t : Nat, 1<s ∧ 1<t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      Nat.fib s + Nat.fib t ^ 2 = w i) ∧ w i ≤ limit ∧ 3 ≤ n - w i ∧ Odd (n-w i)) ∧
    (∀ i j, i<j → w i < w j ∧ Nat.Coprime (n-w i) (n-w j))

theorem witnesses_mathlib {k limit n : Nat} (certificate : CandidateConclusion k limit n) :
    MathlibCandidate k limit n := by
  obtain ⟨w,ent,pairs⟩ := certificate
  refine ⟨w,?_,pairs⟩
  intro i
  obtain ⟨e,b,m,o⟩ := ent i
  exact ⟨eligible_mathlib.mp e,b,m,⟨(n-w i)/2,by omega⟩⟩

theorem candidate_mathlib_iff {k limit n : Nat} :
    CandidateConclusion k limit n ↔ MathlibCandidate k limit n := by
  refine ⟨witnesses_mathlib,?_⟩
  rintro ⟨w,entries,pairs⟩
  refine ⟨w,?_,pairs⟩
  intro i
  obtain ⟨e,b,m,o⟩ := entries i
  obtain ⟨a,t⟩ := o
  exact ⟨eligible_mathlib.mpr e,b,m,by omega⟩

#print axioms candidate_mathlib_iff
end A154258.ResidueCertificate.Core
