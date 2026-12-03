import Mathlib.Order.Interval.Finset.Nat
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

-- BEGIN GLOBAL UNION BOUND
namespace OMA.S_mo_20135

open scoped BigOperators

open scoped Classical in
/-- An edge set violating local sparsity has a nonempty vertex witness. Group the
witnesses by cardinality and overcount using the number of edge sets for each witness. -/
theorem card_bad_edges_le_sum {α : Type*} [DecidableEq α] {n : ℕ}
    (U : Finset α) (W : Finset (Fin n) → Finset α) (m k : ℕ)
    (hWU : ∀ S, W S ⊆ U) (hcard : ∀ S, (W S).card ≤ S.card.choose 2) :
    ((U.powersetCard m).filter (fun E => ∃ S : Finset (Fin n),
        S.card ≤ k ∧ 2 * S.card < (E ∩ W S).card)).card ≤
      ∑ s ∈ Finset.Icc 1 (min k (m / 2)), n.choose s *
        ((s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s)) := by
  classical
  let event (s : ℕ) (S : Finset (Fin n)) :=
    (U.powersetCard m).filter (fun E => 2 * s ≤ (E ∩ W S).card)
  let layer (s : ℕ) := ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion (event s)
  have cover : (U.powersetCard m).filter (fun E => ∃ S : Finset (Fin n),
        S.card ≤ k ∧ 2 * S.card < (E ∩ W S).card) ⊆ (Finset.Icc 1 (min k (m / 2))).biUnion layer := by
    intro E hE
    obtain ⟨hE, S, hSk, hbad⟩ := Finset.mem_filter.mp hE
    have hpos : 1 ≤ S.card := by
      by_contra! h
      have h0 : S.card = 0 := by omega
      have hi : (E ∩ W S).card ≤ (W S).card := Finset.card_le_card Finset.inter_subset_right
      have hw : (W S).card ≤ 0 := by
        simpa only [h0, show Nat.choose 0 2 = 0 by decide] using hcard S
      omega
    have hlen := (Finset.mem_powersetCard.mp hE).2
    have hi : (E ∩ W S).card ≤ E.card := Finset.card_le_card Finset.inter_subset_left
    have half : S.card ≤ m / 2 := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨S.card, Finset.mem_Icc.mpr ⟨hpos, le_min hSk half⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨hE, hbad.le⟩⟩
  have layer_bound (s : ℕ) : (layer s).card ≤ n.choose s *
      ((s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s)) := by
    have single (S : Finset (Fin n)) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s) :
        (event s S).card ≤
          (s.choose 2).choose (2 * s) * (U.card - 2 * s).choose (m - 2 * s) := by
      have hsize := (Finset.mem_powersetCard.mp hS).2
      apply (card_filter_inter_ge_le U (W S) m (2 * s) (hWU S)).trans
      apply Nat.mul_le_mul_right
      apply Nat.choose_le_choose
      simpa only [hsize] using hcard S
    simpa only [layer, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      Finset.card_biUnion_le_card_mul ((Finset.univ : Finset (Fin n)).powersetCard s)
        (event s) _ single
  exact (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun s _ => layer_bound s)))

end OMA.S_mo_20135
