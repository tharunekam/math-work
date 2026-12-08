import PrimePathCanonicalWord
import PrimePathClassification
import PrimePathTerminalReconstruction

/-! A constructive primality criterion for existence of a cyclotomic supplier path. -/

namespace PrimePathCanonicalCriterion

open BranchPathGain BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic
open PrimePathClassification PrimePathTerminalBalance PrimePathTerminalReconstruction
open PrimePathCanonicalWord PrimePathWordUnique

private theorem all_iff {P : Nat → Prop} (ss : List Step) (p : Nat) :
    AllVertices P p ss ↔ ∀ v ∈ vertices p ss, P v := by
  induction ss generalizing p with
  | nil => simp [AllVertices, vertices]
  | cons s ss ih => simp [AllVertices, vertices, ih]

private theorem end_good {P : Nat → Prop} {p : Nat} {ss : List Step}
    (h : AllVertices P p ss) : P (endpoint p ss) := by
  induction ss generalizing p with
  | nil => exact h
  | cons s ss ih => exact ih h.2

/-- The candidate always has the desired rational product, even when some
vertices of the construction are composite. -/
theorem canonical_matches {L : Nat} (hL : 0 < L) (n : Nat) :
    Matches (2^L) (2*n+3) (canonical L n) := by
  have bound := Nat.pow_le_pow_right (n:=2) (by decide) hL
  simp only [Nat.pow_one] at bound
  apply (balance_iff (canonical L n) (by omega : 1 < 2^L)
    (by omega : 3 ≤ 2*n+3) (canonical_endpoint hL n)).mpr
  rw [canonical_total hL n, show 2*n+3-2 = 2*n+1 by omega, Nat.mul_comm]

/-- Comparing with the explicit construction needs primality only at the
end of the supplied path. -/
theorem matches_canonical {L : Nat} (hL : 0 < L) (n : Nat) {ss : List Step}
    (hp : NoProperDivisor (endpoint (2*2^L-1) ss))
    (he : Matches (2^L) (2*n+3) ss) :
    ss.map factor = (canonical L n).map factor ∧
      vertices (2*2^L-1) ss = vertices (2*2^L-1) (canonical L n) := by
  have three : 3 ≤ 2*n+3 := by omega
  have odd : (2*n+3)%2=1 := by omega
  have term := ((realizes_iff hL three odd ss hp).mp he).1
  have prod := canonical_endpoint hL n
  have endEq : endpoint (2*2^L-1) ss = endpoint (2*2^L-1) (canonical L n) := by
    rw [term, ← prod, Nat.mul_comm (2^L+1), Nat.mul_div_cancel _ (Nat.succ_pos _)]
  have bound := Nat.pow_le_pow_right (n:=2) (by decide) hL
  simp only [Nat.pow_one] at bound
  have w := word_unique (by omega : 2 ≤ 2*2^L-1) (power_word hL three odd hp he)
    (canonical_powerWord L n) endEq
  exact ⟨w, vertices_of_word_eq _ w⟩

/-- Existence over arbitrarily many paths reduces exactly to checking the
vertices on one explicitly constructed finite list. -/
theorem realized_iff_canonical_primes {L q : Nat} (hL : 0 < L) (hq : 3 ≤ q)
    (odd : q%2=1) :
    Realized L q ↔ AllVertices NoProperDivisor (2*2^L-1) (canonical L ((q-3)/2)) := by
  let n := (q-3)/2
  have eqn : q = 2*n+3 := by dsimp [n]; omega
  change Realized L q ↔ AllVertices NoProperDivisor (2*2^L-1) (canonical L n)
  constructor
  · rintro ⟨ss, good, h⟩
    have hm : Matches (2^L) (2*n+3) ss := eqn ▸ (show Matches (2^L) q ss from h)
    have lists := (matches_canonical hL n (end_good good) hm).2
    apply (all_iff _ _).mpr
    rw [← lists]
    exact (all_iff _ _).mp good
  · intro good
    exact ⟨canonical L n,good,eqn.symm ▸ canonical_matches hL n⟩

end PrimePathCanonicalCriterion
