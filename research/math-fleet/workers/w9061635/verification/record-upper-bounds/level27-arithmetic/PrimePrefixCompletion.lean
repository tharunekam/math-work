import PrimeWindows

namespace WilsonCRT
open Finset

def primesThrough (t : ℕ) : Finset ℕ := (range (t+1)).filter Nat.Prime

theorem primesThrough_mono {lo hi : ℕ} (h : lo ≤ hi) :
    primesThrough lo ⊆ primesThrough hi := by
  intro p hp
  obtain ⟨bound,prime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp bound) (by omega)),prime⟩

/-- Given the small-prime cutoff lo, the consecutive primes above it have
the least product among all equally large prime sets avoiding that prefix. -/
theorem tail_prime_prefix_le {lo hi : ℕ} (h : lo ≤ hi) (T : Finset ℕ)
    (miss : Disjoint T (primesThrough lo)) (pr : ∀ p ∈ T,p.Prime)
    (size : (primesThrough hi \ primesThrough lo).card = T.card) :
    (∏ p ∈ primesThrough hi \ primesThrough lo,p) ≤ ∏ p ∈ T,p := by
  classical
  let F := primesThrough lo
  let A := primesThrough hi
  have sub : F ⊆ A := primesThrough_mono h
  have card : A.card = (T∪F).card := by
    change (A\F).card=T.card at size
    rw [card_sdiff_of_subset sub] at size
    rw [card_union_of_disjoint miss]
    have := Finset.card_le_card sub
    omega
  have allPrime (p : ℕ) (hp : p ∈ T∪F) : p.Prime := by
    rcases mem_union.mp hp with ht | hf
    · exact pr p ht
    · exact (mem_filter.mp hf).2
  have compare := prime_prefix_le hi (T∪F) card allPrime
  change (∏ p ∈ A,p) ≤ ∏ p ∈ T∪F,p at compare
  rw [←Finset.prod_sdiff (f:=id) sub,Finset.prod_union miss] at compare
  have pos : 0 < ∏ p ∈ F,p := Finset.prod_pos fun p hp => ((mem_filter.mp hp).2 : p.Prime).pos
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_right bad pos
  exact (Nat.not_lt_of_ge compare) strict

/-- A number with n distinct prime divisors contains its exact prefix S and
at least n−|S| distinct larger primes. Their theoretical minimum product
gives a lower bound before any modular representative is considered. -/
theorem prime_intersection_completion {N n lo hi : ℕ} (pos : 0<N)
    (many : n ≤ N.primeFactors.card) (h : lo ≤ hi)
    (size : (primesThrough hi \ primesThrough lo).card +
      (N.primeFactors ∩ primesThrough lo).card = n) :
    (∏ p ∈ N.primeFactors ∩ primesThrough lo,p) *
      (∏ p ∈ primesThrough hi \ primesThrough lo,p) ≤ N := by
  classical
  let P := N.primeFactors
  let F := primesThrough lo
  let S := P∩F
  let A := primesThrough hi\F
  change A.card+S.card=n at size
  have dis : Disjoint (P\F) S := Finset.disjoint_sdiff_inter P F
  have sum : (P\F).card+S.card=P.card := by
    rw [←Finset.card_union_of_disjoint dis]
    change ((P\F)∪(P∩F)).card=P.card
    rw [Finset.sdiff_union_inter]
  change n ≤ P.card at many
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq (show A.card ≤ (P\F).card by omega)
  have away : Disjoint T F := Finset.disjoint_left.mpr fun p ht hf => (mem_sdiff.mp (sub ht)).2 hf
  have pr (p : ℕ) (hp : p∈T) : p.Prime := (Nat.mem_primeFactors.mp (mem_sdiff.mp (sub hp)).1).1
  have amin := tail_prime_prefix_le h T away pr card.symm
  have separate : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hs ht
    exact (mem_sdiff.mp (sub ht)).2 (mem_inter.mp hs).2
  have inside : S∪T ⊆ P := by
    intro p hp
    rcases mem_union.mp hp with hs | ht
    · exact (mem_inter.mp hs).1
    · exact (mem_sdiff.mp (sub ht)).1
  have divides := (Finset.prod_dvd_prod_of_subset (S∪T) P id inside).trans N.prod_primeFactors_dvd
  have bound := Nat.le_of_dvd pos divides
  change (∏ p ∈ S∪T,p) ≤ N at bound
  rw [Finset.prod_union separate] at bound
  exact (Nat.mul_le_mul_left (∏ p ∈ S,p) amin).trans bound

#print axioms tail_prime_prefix_le
#print axioms prime_intersection_completion
end WilsonCRT
