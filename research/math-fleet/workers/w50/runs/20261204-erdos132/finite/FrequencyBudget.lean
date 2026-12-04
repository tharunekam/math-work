module

public import CollinearRare

public section

namespace Erdos132.FrequencyBudget

open Finset
open scoped Classical
open OMA.S_erdos_132

/-- The total budget is the ordered off-diagonal, with each frequent
distance accounting for at least twice (n+1) of its members. -/
theorem frequent_budget (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    let F := D.filter (fun d => A.card < pairMultiplicity A d)
    (2*(A.card+1))*F.card ≤ A.card*(A.card-1) := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.filter (fun d => A.card < pairMultiplicity A d)
  let c := fun d : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card
  change (2*(A.card+1))*F.card ≤ _
  calc
    (2*(A.card+1))*F.card = ∑ _d ∈ F, 2*(A.card+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ F, c d := by
      apply sum_le_sum
      intro d hd
      have h := (mem_filter.mp hd).2
      change A.card < c d / 2 at h
      omega
    _ ≤ ∑ d ∈ D, c d := sum_le_sum_of_subset (filter_subset _ _)
    _ = A.offDiag.card := by
      symm
      apply card_eq_sum_card_fiberwise
      exact fun p hp => mem_image_of_mem _ hp
    _ = A.card*(A.card-1) := by rw [offDiag_card, Nat.mul_sub]; simp

/-- For at least two sites, the number of rare distances plus floor(n/2)
strictly exceeds the number of distinct realized distances. -/
theorem distinct_lt_rare_add_half (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hn : 2 ≤ A.card) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card < (rareDistances A).card + A.card/2 := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.filter (fun d => A.card < pairMultiplicity A d)
  have hb : (2*(A.card+1))*F.card ≤ A.card*(A.card-1) := frequent_budget A
  have hf : F.card < A.card/2 := by
    by_contra! h
    have h₁ : A.card-1 ≤ 2*F.card := by omega
    have h₂ := Nat.mul_le_mul_right (A.card+1) h₁
    have h₃ := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self A.card) (by omega : 0 < A.card-1)
    apply (Nat.not_lt_of_ge ?_) h₃
    calc
      (A.card-1)*(A.card+1) ≤ (2*F.card)*(A.card+1) := h₂
      _ = (2*(A.card+1))*F.card := by ac_rfl
      _ ≤ A.card*(A.card-1) := hb
      _ = (A.card-1)*A.card := Nat.mul_comm _ _
  have heq : D.filter (fun d => ¬ A.card < pairMultiplicity A d) = rareDistances A := by
    ext d
    change (d ∈ D.filter _ ↔ d ∈ D.filter _)
    simp only [mem_filter, not_lt]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,Erdos132.CollinearRare.realized_pos hd,h⟩
    · rintro ⟨hd,_,h⟩
      exact ⟨hd,h⟩
  have hsum := card_filter_add_card_filter_not (s := D) (fun d => A.card < pairMultiplicity A d)
  rw [heq] at hsum
  change F.card + (rareDistances A).card = D.card at hsum
  change D.card < _
  omega

end Erdos132.FrequencyBudget

#print axioms Erdos132.FrequencyBudget.frequent_budget
#print axioms Erdos132.FrequencyBudget.distinct_lt_rare_add_half
