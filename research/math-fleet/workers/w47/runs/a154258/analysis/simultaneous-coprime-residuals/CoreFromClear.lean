module

prelude
public import CoreCandidateCatalog
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
open Nat A154258.ResidueCertificate

theorem from_clear_row {k parity limit n : Nat} (s : Fin k → CandidateStamp) (bad : List Condition)
    (facts : RowFacts k parity limit s bad) (size : limit + 3 ≤ n) (parityEq : n%2=parity)
    (clear : ∀ c∈bad, ¬holds n c) : CandidateConclusion k limit n := by
  obtain ⟨primes,entries,pairs⟩ := facts
  have entry (i : Fin k) : Eligible (s i).1 ∧ (s i).1≤limit ∧
      3≤n-(s i).1 ∧ (n-(s i).1)%2=1 := by
    obtain ⟨a,b,odd,sum,bound,par⟩ := entries i
    change (s i).1≤limit at bound
    change (s i).1%2≠parity at par
    have hit : Eligible (s i).1 :=
      ⟨(s i).2.1,(s i).2.2,a,b,odd,sum⟩
    exact ⟨hit,bound,by omega,by omega⟩
  refine ⟨fun i => (s i).1,?_,?_⟩
  · intro i
    obtain ⟨e,b,p,odd⟩ := entry i
    change Eligible (s i).1 ∧ (s i).1≤limit ∧ 3≤n-(s i).1 ∧ (n-(s i).1)%2=1
    exact ⟨e,b,p,odd⟩
  · intro i h lt
    obtain ⟨order,divides⟩ := pairs i h lt
    change (s i).1<(s h).1 at order
    have item := entry i
    have endBound : (s h).1 ≤ limit := (entry h).2.1
    have endN : (s h).1 ≤ n := by omega
    exact ⟨order,coprime_translated (Nat.le_of_lt order) endN item.2.2.2
      bad primes divides clear⟩

#print axioms from_clear_row
end A154258.ResidueCertificate.Core
