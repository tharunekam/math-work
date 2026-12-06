import ResidualFactorKernel
import FiveFinite

set_option autoImplicit false
namespace A154258.ResidueCertificate
open Nat A154258.Five

abbrev CandidateStamp := ℕ × ℕ × ℕ
abbrev RowFacts (k parity limit : ℕ) (s : Fin k → CandidateStamp) (bad : List Condition) :=
  (∀ a∈bad, a.modulus.Prime) ∧
  (∀ i, 2≤(s i).2.1 ∧ 2≤(s i).2.2 ∧
    (fib (s i).2.1%2=1 ∨ fib (s i).2.2%2=1) ∧
    fib (s i).2.1+fib (s i).2.2^2=(s i).1 ∧ (s i).1≤limit ∧ (s i).1%2≠parity) ∧
  (∀ i j, i<j → (s i).1<(s j).1 ∧
    (s j).1-(s i).1 ∣ (supportedProduct (s i).1 bad)^11)

abbrev CandidateConclusion (k limit n : ℕ) :=
  ∃ h : Fin k → ℕ,
    (∀ i, Eligible (h i) ∧ h i≤limit ∧ 3≤n-h i ∧ Odd (n-h i)) ∧
    (∀ i j, i<j → h i<h j ∧ Coprime (n-h i) (n-h j))

theorem from_accepted_catalog {k rows parity limit n : ℕ}
    (id : ℕ→Fin rows) (stamps : Fin rows→Fin k→CandidateStamp)
    (conflicts : Fin rows→List Condition) (node : ℕ→Node) (root : ℕ)
    (checked : ∀ j, j≤root → verifyNode node (fun a=>conflicts (id a)) j=true)
    (initial : (node root).assumptions=[])
    (facts : ∀ j, RowFacts k parity limit (stamps j) (conflicts j))
    (size : limit+3≤n) (parityEq : n%2=parity) : CandidateConclusion k limit n := by
  obtain ⟨j,clear⟩ := accepted_covers node (fun a => conflicts (id a)) root checked initial n
  let s:=stamps (id j)
  obtain ⟨primes,entries,pairs⟩ := facts (id j)
  have entry (i : Fin k) : Eligible (s i).1 ∧ (s i).1≤limit ∧
      3≤n-(s i).1 ∧ (n-(s i).1)%2=1 := by
    obtain ⟨a,b,odd,sum,bound,par⟩ := entries i
    change (s i).1≤limit at bound
    change (s i).1%2≠parity at par
    have mkOdd (x : ℕ) (o : x%2=1) : Odd x := ⟨x/2,by omega⟩
    have hit : Eligible (s i).1 :=
      ⟨(s i).2.1,(s i).2.2,a,b,odd.imp (mkOdd _) (mkOdd _),sum⟩
    exact ⟨hit,bound,by omega,by omega⟩
  refine ⟨fun i => (s i).1,?_,?_⟩
  · intro i
    obtain ⟨e,b,p,odd⟩ := entry i
    change Eligible (s i).1 ∧ (s i).1≤limit ∧ 3≤n-(s i).1 ∧ Odd (n-(s i).1)
    exact ⟨e,b,p,⟨(n-(s i).1)/2,by omega⟩⟩
  · intro i h lt
    obtain ⟨order,divides⟩ := pairs i h lt
    change (s i).1<(s h).1 at order
    have item := entry i
    have endBound : (s h).1 ≤ limit := (entry h).2.1
    have endN : (s h).1 ≤ n := by omega
    exact ⟨order,coprime_of_product_certificate (Nat.le_of_lt order) endN item.2.2.2
      (conflicts (id j)) primes divides clear⟩

#print axioms from_accepted_catalog
end A154258.ResidueCertificate
