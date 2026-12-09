import LeastAdditionalPrime

namespace WilsonCRT
open Finset

/-- A selected support and a lower bound for every remaining factor give a
power lower bound for any product having at least k distinct factors. -/
theorem support_power_lower_bound {N k p : ℕ} (P S : Finset ℕ)
    (positive : 0 < N) (inside : S ⊆ P) (many : k ≤ P.card)
    (divides : (∏ q ∈ P,q) ∣ N)
    (remaining : ∀ q ∈ P\S,p ≤ q) :
    (∏ q ∈ S,q)*p^(k-S.card) ≤ N := by
  classical
  have enough : k-S.card ≤ (P\S).card := by
    rw [Finset.card_sdiff_of_subset inside]
    omega
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq enough
  have separate : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro q hs ht
    exact (mem_sdiff.mp (sub ht)).2 hs
  have subset : S∪T ⊆ P := by
    intro q hq
    rcases mem_union.mp hq with hs | ht
    · exact inside hs
    · exact (mem_sdiff.mp (sub ht)).1
  have product : (∏ q ∈ S,q)*(∏ q ∈ T,q) ≤ N := by
    have lower := Nat.le_of_dvd positive
      ((Finset.prod_dvd_prod_of_subset (S∪T) P id subset).trans divides)
    rw [Finset.prod_union separate] at lower
    exact lower
  have power : p^T.card ≤ ∏ q ∈ T,q := by
    apply Finset.pow_card_le_prod _ id
    intro q hq
    exact remaining q (sub hq)
  rw [size] at power
  exact (Nat.mul_le_mul_left (∏ q ∈ S,q) power).trans product

/-- A checked power threshold guarantees that one of the additional prime
factors occurs in a finite interval above the observed prefix. -/
theorem exists_bounded_additional_prime {N k lo bound cap : ℕ}
    (positive : 0 < N) (many : k ≤ N.primeFactors.card) (upper : N ≤ cap)
    (threshold : cap <
      (∏ q ∈ N.primeFactors ∩ primesThrough lo,q)*
        (bound+1)^(k-(N.primeFactors ∩ primesThrough lo).card)) :
    ∃ p ∈ N.primeFactors\primesThrough lo,p ≤ bound := by
  classical
  let P := N.primeFactors
  let S := P ∩ primesThrough lo
  by_contra none
  have large (p : ℕ) (hp : p ∈ P\S) : bound+1 ≤ p := by
    have original : p ∈ P\primesThrough lo := by
      obtain ⟨inP,outside⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨inP,fun member => outside (mem_inter.mpr ⟨inP,member⟩)⟩
    by_contra! small
    exact none ⟨p,original,by omega⟩
  have lower := support_power_lower_bound P S positive Finset.inter_subset_left many
    N.prod_primeFactors_dvd large
  exact (Nat.not_lt_of_ge (lower.trans upper)) threshold

#print axioms support_power_lower_bound
#print axioms exists_bounded_additional_prime
end WilsonCRT
