import CircleDifferenceRows
namespace Erdos132.CircleDifferences
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]

/-- Each exceptional unordered edge has at most two orientations. The caller
supplies the sum of those costs; the bound does not charge the full cost at
each individual ratio. -/
theorem aggregate_good (B bad : Finset G) (sub : bad ⊆ diffs B) (cost : G → ℕ)
    (q total : ℕ) (budget : (∑g ∈ diffs B, cost g) ≤ total)
    (good : ∀g ∈ diffs B, g ∉ bad → B.card ≤ (row B g).card + q + cost g) :
    ((diffs B).card - bad.card) * (B.card - q) ≤ B.card^2 + total := by
  classical
  let U := diffs B \ bad
  have usize : U.card = (diffs B).card - bad.card := card_sdiff_of_subset sub
  have sumRows : (∑g ∈ U, (row B g).card) ≤ B.card^2 := by
    rw [← row_mass B]
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  have sumCost : (∑g ∈ U, cost g) ≤ total := le_trans
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)) budget
  calc
    _ = ∑_g ∈ U, (B.card-q) := by simp [usize]
    _ ≤ ∑g ∈ U, ((row B g).card+cost g) := by
      apply sum_le_sum
      intro g hg
      obtain ⟨realized,ordinary⟩ := mem_sdiff.mp hg
      have bound := good g realized ordinary
      omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

/-- When the ratio group has t missing sites, every individual row has
deficit at most t. This estimate charges t only at exceptional ratios. -/
theorem aggregate_deficit (B bad : Finset G) (sub : bad ⊆ diffs B)
    (cost : G → ℕ) (q t total : ℕ) (size : (diffs B).card = B.card + t)
    (budget : (∑g ∈ diffs B, cost g) ≤ total)
    (good : ∀g ∈ diffs B, g ∉ bad → B.card ≤ (row B g).card + q + cost g) :
    B.card * t ≤ (diffs B).card * q + total + bad.card * t := by
  classical
  have filterEq : (diffs B).filter (fun g => g ∈ bad) = bad := by
    ext g
    exact ⟨fun hg => (mem_filter.mp hg).2, fun hg => mem_filter.mpr ⟨sub hg,hg⟩⟩
  have extra : (∑g ∈ diffs B, if g ∈ bad then t else 0) = bad.card*t := by
    rw [← sum_filter, filterEq]
    simp
  have localBound (g : G) (hg : g ∈ diffs B) :
      B.card-(row B g).card ≤ q+cost g+(if g ∈ bad then t else 0) := by
    by_cases hb : g ∈ bad
    · rw [if_pos hb]
      have bound := row_lower B hg
      omega
    · rw [if_neg hb]
      have bound := good g hg hb
      omega
  have count := sum_le_sum localBound
  simp only [sum_add_distrib] at count
  rw [extra] at count
  have const : (∑_g ∈ diffs B,q) = (diffs B).card*q := by simp
  rw [const] at count
  have mass := deficit_mass B
  have product : (diffs B).card * B.card = B.card^2 + B.card*t := by rw [size]; ring
  rw [product] at mass
  omega

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.aggregate_good
#print axioms Erdos132.CircleDifferences.aggregate_deficit
