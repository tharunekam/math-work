import OMAReductions.R_oeis_a059958_R1_H2_R1
import PrimeWindows
import ExactHigherWitnesses
import RefinedHigherWitnesses
import ShortJumpWindows

namespace WilsonShortJumps
open Finset OMA.S_oeis_a059958

/-- An attained factor count is an exact Wilson level with the same first
index. It is the final level of its group of coincident first thresholds. -/
theorem exact_at_attained_count (n : ℕ) :
    let k := (a n*(a n+1)).primeFactors.card
    n ≤ k ∧ a k = a n ∧ a k = base k-1 := by
  let k := (a n*(a n+1)).primeFactors.card
  obtain ⟨pos,many⟩ := Record23.least_spec n
  change n ≤ k at many
  have lower := Record23.monotone_a many
  have upper : a k ≤ a n := Record23.least_le pos (by exact le_rfl)
  have eq : a k = a n := le_antisymm upper lower
  refine ⟨many,eq,(Record23.eq_iff_exact k).mpr ?_⟩
  change (a k*(a k+1)).primeFactors.card = k
  rw [eq]

/-- A one-level upper bound on overshoot means failure at the lower level
forces success at its immediate successor. -/
theorem exact_here_or_next {n : ℕ} (small : (a n*(a n+1)).primeFactors.card ≤ n+1) :
    a n = base n-1 ∨ (a (n+1) = a n ∧ a (n+1) = base (n+1)-1) := by
  obtain ⟨lower,eq,exactness⟩ := exact_at_attained_count n
  by_cases h : (a n*(a n+1)).primeFactors.card = n
  · left
    exact (Record23.eq_iff_exact n).mpr h
  · right
    have next : (a n*(a n+1)).primeFactors.card = n+1 := by omega
    rw [next] at eq exactness
    exact ⟨eq,exactness⟩

/-- Each of 24–25, 25–26 and 26–27 contains an exact level. -/
theorem three_adjacent_pairs (n : ℕ) (lo : 24 ≤ n) (hi : n ≤ 26) :
    a n = base n-1 ∨ (a (n+1) = a n ∧ a (n+1) = base (n+1)-1) := by
  apply exact_here_or_next
  have pos := (Record23.least_spec n).1
  rcases (show n = 24 ∨ n = 25 ∨ n = 26 by omega) with rfl | rfl | rfl
  · have bound := WilsonCRT.no_count_before_prime_prefix (k:=26) (t:=101)
      (M:=11633946302454493380) (by decide +kernel) (by decide +kernel)
      pos WilsonNewTable.upper_exact_24.2.1
    omega
  · have bound := WilsonCRT.no_count_before_prime_prefix (k:=27) (t:=103)
      (M:=63802619805897502530) (by decide +kernel) (by decide +kernel)
      pos WilsonNewTable.upper_exact_25.2.1
    omega
  · have bound := WilsonSortedWindow.count_through_26_witness pos WilsonNewTable.upper_exact_26.2.1
    omega

/-- Two different levels between 24 and 27 already satisfy the original
Wilson equality. One belongs to each disjoint pair. -/
theorem two_distinct_exact_levels :
    ∃ i j : ℕ, 24 ≤ i ∧ i ≤ 25 ∧ 26 ≤ j ∧ j ≤ 27 ∧ i < j ∧
      a i = base i-1 ∧ a j = base j-1 := by
  have first := three_adjacent_pairs 24 (by decide) (by decide)
  have second := three_adjacent_pairs 26 (by decide) (by decide)
  rcases first with a24 | ⟨_,a25⟩ <;> rcases second with a26 | ⟨_,a27⟩
  · exact ⟨24,26,by decide,by decide,by decide,by decide,by decide,a24,a26⟩
  · exact ⟨24,27,by decide,by decide,by decide,by decide,by decide,a24,a27⟩
  · exact ⟨25,26,by decide,by decide,by decide,by decide,by decide,a25,a26⟩
  · exact ⟨25,27,by decide,by decide,by decide,by decide,by decide,a25,a27⟩

theorem exact_in_31_to_33 :
    ∃ k : ℕ, 31 ≤ k ∧ k ≤ 33 ∧ a k = a 31 ∧ a k = base k-1 := by
  obtain ⟨lower,eq,exactness⟩ := exact_at_attained_count 31
  have cap := WilsonSortedWindow.count_through_31_witness (Record23.least_spec 31).1
    WilsonRefinedWitnesses.upper_exact_31.2.1
  exact ⟨_,lower,by omega,eq,exactness⟩

theorem exact_in_34_to_37 :
    ∃ k : ℕ, 34 ≤ k ∧ k ≤ 37 ∧ a k = a 34 ∧ a k = base k-1 := by
  obtain ⟨lower,eq,exactness⟩ := exact_at_attained_count 34
  have cap := WilsonSortedWindow.count_through_34_witness (Record23.least_spec 34).1
    WilsonRefinedWitnesses.upper_exact_34.2.1
  exact ⟨_,lower,by omega,eq,exactness⟩

#print axioms exact_at_attained_count
#print axioms exact_here_or_next
#print axioms three_adjacent_pairs
#print axioms two_distinct_exact_levels
#print axioms exact_in_31_to_33
#print axioms exact_in_34_to_37
end WilsonShortJumps
