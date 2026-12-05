import FrequencyBudget

namespace Erdos132.FrequencyBudget
open Finset
open scoped Classical
open OMA.S_erdos_132
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- If the frequent-distance lower bounds exhaust the ordered-pair budget
except for two directed copies of the rare edge, then the unique rare
distance occurs once, and every other realized length occurs n+1 times.
The budget hypothesis is an equality, so this does not assume a parity
theorem for the off-diagonal fibers. -/
theorem saturated_counts (A : Finset Plane) (d : ℝ)
    (hd : d∈rareDistances A) (hr : (rareDistances A).card≤1)
    (budget : 2*(A.card+1)*((A.offDiag.image (fun p => dist p.1 p.2)).card-1)+2
      = A.card*(A.card-1)) :
    pairMultiplicity A d=1 ∧
      ∀ t∈A.offDiag.image (fun p => dist p.1 p.2), t≠d →
        pairMultiplicity A t=A.card+1 := by
  classical
  let D := A.offDiag.image (fun p => dist p.1 p.2)
  let F := D.erase d
  let c := fun t : ℝ => (A.offDiag.filter (fun p => dist p.1 p.2=t)).card
  have hdD : d∈D := (mem_filter.mp hd).1
  have rare_eq : rareDistances A={d} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hd)
    simpa using hr
  have hFc : F.card = D.card-1 := card_erase_of_mem hdD
  have hbudget : 2*(A.card+1)*F.card+2=A.card*(A.card-1) := by
    rw [hFc]
    exact budget
  have hDsum : (∑ t∈D, c t)=A.card*(A.card-1) := by
    calc
      _ = A.offDiag.card := by
        symm
        apply card_eq_sum_card_fiberwise
        exact fun p hp => mem_image_of_mem _ hp
      _ = A.card*(A.card-1) := by rw [offDiag_card, Nat.mul_sub]; simp
  have hsum : (∑ t∈F, c t)+c d=A.card*(A.card-1) := by
    rw [show F=D.erase d by rfl, sum_erase_add _ _ hdD, hDsum]
  have hd2 : 2≤c d := by
    have h := Erdos132.CollinearRare.realized_pos hdD
    change 0<c d/2 at h
    omega
  have lower (t : ℝ) (ht : t∈F) : 2*(A.card+1)≤c t := by
    by_contra! bad
    have hpos := Erdos132.CollinearRare.realized_pos (mem_erase.mp ht).2
    have hle : pairMultiplicity A t≤A.card := by
      change c t/2≤A.card
      omega
    have rare : t∈rareDistances A := mem_filter.mpr ⟨(mem_erase.mp ht).2,hpos,hle⟩
    rw [rare_eq,mem_singleton] at rare
    exact (mem_erase.mp ht).1 rare
  have hsumLower : 2*(A.card+1)*F.card≤∑ t∈F, c t := by
    calc
      _ = ∑ _t∈F, 2*(A.card+1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun t ht => lower t ht)
  have hdeq : c d=2 := by omega
  have hFeq : (∑ t∈F, c t)=2*(A.card+1)*F.card := by omega
  constructor
  · change c d/2=1
    omega
  · intro t ht ne
    have htF : t∈F := mem_erase.mpr ⟨ne,ht⟩
    have hrest : 2*(A.card+1)*(F.erase t).card≤∑ u∈F.erase t, c u := by
      calc
        _ = ∑ _u∈F.erase t, 2*(A.card+1) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun u hu => lower u (mem_of_mem_erase hu))
    have hc : (F.erase t).card+1=F.card := by
      rw [card_erase_of_mem htF]
      have := card_pos.mpr ⟨t,htF⟩
      omega
    have hm : 2*(A.card+1)*(F.erase t).card+2*(A.card+1)=2*(A.card+1)*F.card := by
      calc
        _ = 2*(A.card+1)*((F.erase t).card+1) := by ring
        _ = _ := by rw [hc]
    have htSum := sum_erase_add F c htF
    have hlow := lower t htF
    have htEq : c t=2*(A.card+1) := by omega
    change c t/2=A.card+1
    omega

/-- For an even set at the maximum possible spectrum size under failure,
the budget is saturated. Every non-diameter length is exactly n+1
provided the diameter is known rare. -/
theorem even_saturated_counts (A : Finset Plane) (m : ℕ) (hm : 1 ≤ m)
    (hn : A.card=2*m)
    (hD : (A.offDiag.image (fun p => dist p.1 p.2)).card=m)
    (d : ℝ) (hd : d∈rareDistances A) (hr : (rareDistances A).card≤1) :
    pairMultiplicity A d=1 ∧
      ∀ t∈A.offDiag.image (fun p => dist p.1 p.2), t≠d →
        pairMultiplicity A t=A.card+1 := by
  apply saturated_counts A d hd hr
  rw [hn,hD]
  cases m with
  | zero => omega
  | succ k =>
    have h : 2*(k+1)-1=2*k+1 := by omega
    change 2*(2*(k+1)+1)*((k+1)-1)+2=2*(k+1)*(2*(k+1)-1)
    rw [h, Nat.add_sub_cancel]
    ring

end Erdos132.FrequencyBudget
#print axioms Erdos132.FrequencyBudget.saturated_counts
#print axioms Erdos132.FrequencyBudget.even_saturated_counts
