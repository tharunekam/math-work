import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace OMA.S_mo_20135

theorem card_filter_inter_ge_eq_zero_of_lt {α : Type*} [DecidableEq α]
    (U W : Finset α) (m r : ℕ) (hmr : m < r) :
    ((U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro E hE
  obtain ⟨hE, hlocal⟩ := Finset.mem_filter.mp hE
  have hcard := (Finset.mem_powersetCard.mp hE).2
  have hi : (E ∩ W).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Count the possible choices of an `r`-subset of a candidate's intersection with `W`.
Candidates admitting several witnesses only increase the upper bound. -/
theorem card_filter_inter_ge_le {α : Type*} [DecidableEq α]
    (U W : Finset α) (m r : ℕ) (hWU : W ⊆ U) :
    ((U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card)).card ≤
      W.card.choose r * (U.card - r).choose (m - r) := by
  by_cases hrm : r ≤ m
  · let containing (R : Finset α) := (U.powersetCard m).filter (R ⊆ ·)
    have cover : (U.powersetCard m).filter (fun E => r ≤ (E ∩ W).card) ⊆
        (W.powersetCard r).biUnion containing := by
      intro E hE
      obtain ⟨hE, hlocal⟩ := Finset.mem_filter.mp hE
      obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq hlocal
      refine Finset.mem_biUnion.mpr ⟨R, Finset.mem_powersetCard.mpr
        ⟨hR.trans Finset.inter_subset_right, hcard⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hE, hR.trans Finset.inter_subset_left⟩
    have hcount : ∀ R ∈ W.powersetCard r, (containing R).card ≤
        (U.card - r).choose (m - r) := by
      intro R hR
      obtain ⟨hRW, hcard⟩ := Finset.mem_powersetCard.mp hR
      exact le_of_eq (by
        change ((U.powersetCard m).filter (R ⊆ ·)).card = _
        rw [Finset.card_filter_powersetCard_subset R U m
          (hRW.trans hWU) (hcard.trans_le hrm), hcard])
    simpa only [Finset.card_powersetCard] using
      (Finset.card_le_card cover).trans
        (Finset.card_biUnion_le_card_mul _ containing _ hcount)
  · rw [card_filter_inter_ge_eq_zero_of_lt U W m r (by omega)]
    exact Nat.zero_le _

end OMA.S_mo_20135
