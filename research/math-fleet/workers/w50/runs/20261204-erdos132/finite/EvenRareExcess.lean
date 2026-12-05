import CollinearRare

namespace Erdos132.FrequencyBudget

open Finset
open scoped Classical
open OMA.S_erdos_132

/-- Every nonrare length consumes at least n+1 unordered pairs, and each
rare length still consumes at least one. The inequality counts both costs. -/
theorem occupied_budget (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    let D := A.offDiag.image (fun p => dist p.1 p.2)
    2*(A.card+1)*(D \ rareDistances A).card + 2*(rareDistances A).card ≤ A.card*(A.card-1) := by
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
  have rare (t : ℝ) (ht : t ∈ R) : 2 ≤ c t := by
    have h := Erdos132.CollinearRare.realized_pos (sub ht)
    change 0 < c t/2 at h
    omega
  have directed : (∑ t ∈ D, c t) = A.card*(A.card-1) := by
    calc
      _ = A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _ = _ := by rw [offDiag_card, Nat.mul_sub]; simp
  change 2*(A.card+1)*(D \ R).card + 2*R.card ≤ _
  calc
    _ = (∑ _t ∈ D \ R, 2*(A.card+1)) + ∑ _t ∈ R, 2 := by simp [Nat.mul_comm]
    _ ≤ (∑ t ∈ D \ R, c t) + ∑ t ∈ R, c t :=
      Nat.add_le_add (sum_le_sum common) (sum_le_sum rare)
    _ = ∑ t ∈ D, c t := sum_sdiff sub
    _ = _ := directed

private theorem even_budget_arithmetic (m f r d : ℕ) (partition : f+r=d)
    (room : 2*(2*m+1)*f + 2*r ≤ (2*m)*(2*m-1)) (wide : m < d) : d+2 ≤ m+r := by
  cases m with
  | zero => simp at room; omega
  | succ u =>
    by_contra! bad
    have first : u ≤ f := by omega
    have factor : 2*(u+1)-1 = 2*u+1 := by omega
    have total : (2*(u+1))*(2*(u+1)-1) = 2*(2*(u+1)+1)*u+2 := by rw [factor]; ring
    change 2*(2*(u+1)+1)*f + 2*r ≤ (2*(u+1))*(2*(u+1)-1) at room
    rw [total] at room
    have firstCost := Nat.mul_le_mul_left (2*(2*(u+1)+1)) first
    have one : r ≤ 1 := by omega
    have further : u+1 ≤ f := by omega
    have excess : 2*(2*(u+1)+1)*u + 2*(2*(u+1)+1) ≤ 2*(2*(u+1)+1)*f := calc
      _ = 2*(2*(u+1)+1)*(u+1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ further
    omega

/-- For 2m sites, as soon as the spectrum has more than m lengths, the
number of rare lengths exceeds the excess over m by at least two. -/
theorem even_rare_excess (A : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (size : A.card = 2*m)
    (wide : m < (A.offDiag.image (fun p => dist p.1 p.2)).card) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card + 2 ≤ m + (rareDistances A).card := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  have sub : rareDistances A ⊆ D := filter_subset _ _
  have partition := card_sdiff_add_card_eq_card sub
  have room := occupied_budget A
  change 2*(A.card+1)*(D \ rareDistances A).card + 2*(rareDistances A).card ≤ A.card*(A.card-1) at room
  rw [size] at room
  exact even_budget_arithmetic m _ _ _ partition room wide

theorem three_rare_of_even_wide (A : Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ) (size : A.card = 2*m)
    (wide : m < (A.offDiag.image (fun p => dist p.1 p.2)).card) : 3 ≤ (rareDistances A).card := by
  have bound := even_rare_excess A m size wide
  omega

end Erdos132.FrequencyBudget

#print axioms Erdos132.FrequencyBudget.occupied_budget
#print axioms Erdos132.FrequencyBudget.even_rare_excess
#print axioms Erdos132.FrequencyBudget.three_rare_of_even_wide
