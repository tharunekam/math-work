import Mathlib

namespace WilsonCRT
open Finset

/-- The prime support below a cutoff has the smallest product among all prime
supports of the same cardinality. The common-factor cancellation is the
argument used for the 23-prime cutoff in the Wilson registered reduction. -/
theorem prime_prefix_le (t : ℕ) (S : Finset ℕ)
    (size : ((range (t+1)).filter Nat.Prime).card=S.card)
    (prime : ∀ p ∈ S,p.Prime) :
    (∏ p ∈ (range (t+1)).filter Nat.Prime,p) ≤ ∏ p ∈ S,p := by
  classical
  let T := (range (t+1)).filter Nat.Prime
  have same : (T\S).card=(S\T).card := Finset.card_sdiff_comm size
  have low : (∏ p ∈ T\S,p) ≤ t^(T\S).card := by
    apply Finset.prod_le_pow_card _ id
    intro p hp
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
  have high : t^(S\T).card ≤ ∏ p ∈ S\T,p := by
    apply Finset.pow_card_le_prod _ id
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    have outside : ¬p < t+1 := fun h => ht (mem_filter.mpr ⟨mem_range.mpr h,prime p hs⟩)
    change t ≤ p
    omega
  rw [same] at low
  have combined := Nat.mul_le_mul_right (∏ p ∈ T∩S,p) (low.trans high)
  rw [← prod_union (Finset.disjoint_sdiff_inter T S),sdiff_union_inter] at combined
  rw [inter_comm T S,← prod_union (Finset.disjoint_sdiff_inter S T),sdiff_union_inter] at combined
  exact combined

/-- If the pronic product at M falls below the k-th primorial, every
positive index through M has fewer than k distinct prime factors. -/
theorem no_count_before_prime_prefix {k t M m : ℕ}
    (size : ((range (t+1)).filter Nat.Prime).card=k)
    (bound : M*(M+1) < ∏ p ∈ (range (t+1)).filter Nat.Prime,p)
    (positive : 1 ≤ m) (small : m ≤ M) : (m*(m+1)).primeFactors.card < k := by
  by_contra! overshoot
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq overshoot
  have prime : ∀ p ∈ S,p.Prime := fun p hp => (Nat.mem_primeFactors.mp (sub hp)).1
  have low := prime_prefix_le t S (size.trans card.symm) prime
  have div := (Finset.prod_dvd_prod_of_subset S _ id sub).trans (m*(m+1)).prod_primeFactors_dvd
  have upper := Nat.le_of_dvd (show 0 < m*(m+1) by positivity) div
  have mono := Nat.mul_le_mul small (Nat.succ_le_succ small)
  exact (Nat.not_lt_of_ge ((low.trans upper).trans mono)) bound

theorem no_25_through_primorial_window {m : ℕ} (positive : 1 ≤ m)
    (small : m ≤ 1518409682511777986) : (m*(m+1)).primeFactors.card < 25 :=
  no_count_before_prime_prefix (t:=97) (by decide +kernel) (by decide +kernel) positive small

theorem no_26_through_primorial_window {m : ℕ} (positive : 1 ≤ m)
    (small : m ≤ 15259828451149028591) : (m*(m+1)).primeFactors.card < 26 :=
  no_count_before_prime_prefix (t:=101) (by decide +kernel) (by decide +kernel) positive small

theorem no_27_through_primorial_window {m : ℕ} (positive : 1 ≤ m)
    (small : m ≤ 154870344252620644107) : (m*(m+1)).primeFactors.card < 27 :=
  no_count_before_prime_prefix (t:=103) (by decide +kernel) (by decide +kernel) positive small

#print axioms no_25_through_primorial_window
#print axioms no_26_through_primorial_window
#print axioms no_27_through_primorial_window
end WilsonCRT
