import FrequencyBudget

namespace Erdos132.FrequencyBudget

open Finset
open scoped Classical
open OMA.S_erdos_132

/-- A uniform budget retains the actual number of pairs consumed by all rare distances. -/
theorem weighted_rare_budget (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    2*(A.card+1)*(D \ rareDistances A).card + 2*(∑ d ∈ rareDistances A, pairMultiplicity A d) ≤ A.card*(A.card-1) := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let R := rareDistances A
  let c := fun d : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card
  have sub : R ⊆ D := filter_subset _ _
  have common (t : ℝ) (ht : t ∈ D \ R) : 2*(A.card+1) ≤ c t := by
    obtain ⟨hd,unusual⟩ := mem_sdiff.mp ht
    have positive := Erdos132.CollinearRare.realized_pos hd
    have heavy : A.card < pairMultiplicity A t := by
      by_contra! small
      exact unusual (mem_filter.mpr ⟨hd,positive,small⟩)
    change A.card < c t/2 at heavy
    omega
  have rare (t : ℝ) (_ : t ∈ R) : 2*pairMultiplicity A t ≤ c t := by
    change 2*(c t/2) ≤ c t
    omega
  have directed : (∑ t ∈ D, c t) = A.card*(A.card-1) := by
    calc
      _ = A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _ = _ := by rw [offDiag_card, Nat.mul_sub]; simp
  change 2*(A.card+1)*(D \ R).card + 2*(∑ t ∈ R, pairMultiplicity A t) ≤ _
  calc
    _ = (∑ _t ∈ D \ R, 2*(A.card+1)) + ∑ t ∈ R, 2*pairMultiplicity A t := by simp [Finset.mul_sum, Nat.mul_comm]
    _ ≤ (∑ t ∈ D \ R, c t) + ∑ t ∈ R, c t :=
      Nat.add_le_add (sum_le_sum common) (sum_le_sum rare)
    _ = ∑ t ∈ D, c t := sum_sdiff sub
    _ = _ := directed


/-- At the critical odd spectrum, exactly two rare colours together occupy
at most m+2 edges of the complete graph on 2m+1 sites. -/
theorem odd_rare_mass (A : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (hm : 1 ≤ m)
    (size : A.card = 2*m+1)
    (many : m+1 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (few : (rareDistances A).card ≤ 2) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card = m+1 ∧ (rareDistances A).card = 2 ∧
    (∑ t ∈ rareDistances A, pairMultiplicity A t) ≤ m+2 := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  change m+1 ≤ D.card at many
  change D.card = m+1 ∧ _
  have basic := distinct_lt_rare_add_half A (by omega)
  change D.card < (rareDistances A).card + A.card/2 at basic
  have count : D.card=m+1 := by omega
  have rare_eq : (rareDistances A).card=2 := by omega
  refine ⟨count, rare_eq, ?_⟩
  have incl : rareDistances A ⊆ D := filter_subset _ _
  have partition := card_sdiff_add_card_eq_card incl
  have budget := weighted_rare_budget A
  change 2*(A.card+1)*(D \ rareDistances A).card +
    2*(∑ t ∈ rareDistances A, pairMultiplicity A t) ≤ A.card*(A.card-1) at budget
  cases m with
  | zero => omega
  | succ u =>
    have frequent : (D \ rareDistances A).card = u := by omega
    have identity : (2*(u+1)+1)*(2*(u+1)) =
        2*((2*(u+1)+1)+1)*u + 2*((u+1)+2) := by ring
    rw [size,frequent] at budget
    have pred : 2*(u+1)+1-1 = 2*(u+1) := by omega
    rw [pred,identity] at budget
    omega

theorem odd_sparse_distance (A : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (hm : 1 ≤ m)
    (size : A.card = 2*m+1)
    (many : m+1 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card)
    (few : (rareDistances A).card ≤ 2) :
    ∃ t ∈ rareDistances A, pairMultiplicity A t ≤ (m+2)/2 := by
  classical
  obtain ⟨_,count,total⟩ := odd_rare_mass A m hm size many few
  obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp count
  rw [pair] at total ⊢
  simp [ne] at total
  by_cases ha : pairMultiplicity A a ≤ (m+2)/2
  · exact ⟨a, by simp, ha⟩
  · exact ⟨b, by simp, by omega⟩

end Erdos132.FrequencyBudget
#print axioms Erdos132.FrequencyBudget.weighted_rare_budget
#print axioms Erdos132.FrequencyBudget.odd_rare_mass
#print axioms Erdos132.FrequencyBudget.odd_sparse_distance
