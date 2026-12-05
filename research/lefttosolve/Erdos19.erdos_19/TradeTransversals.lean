import PlusOne
import DisjointTransversals

open Finset

namespace EFLTrades

private theorem sharp_reserved_slots {u t a b q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (aq : a ≤ q) (bq : b ≤ q) (slots : u + t ≤ a*b) (common : a + b ≤ t + q) :
    u + q ≤ q*q := by
  zify at *
  nlinarith only [slots, common, mul_nonneg (sub_nonneg.mpr aq) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr bq) (sub_nonneg.mpr (ha.trans aq))]

/-- If the negative side of a zero-mass trade has q leaders, at most
q(q-1) uncovered lines can meet all leaders. Negating the coefficients
permits use of the smaller sign class. -/
theorem uncovered_trade_bound {n r : ℕ} (K U : Finset (Finset (Fin n)))
    (w : Finset (Fin n) → ℝ) (hr : 2 ≤ r) (rank : ∀ A ∈ K, r ≤ A.card)
    (linear : ∀ A ∈ K ∪ U, ∀ B ∈ K ∪ U, A ≠ B → (A ∩ B).card ≤ 1)
    (separate : Disjoint K U) (hits : ∀ A ∈ K, ∀ B ∈ U, (A ∩ B).Nonempty)
    (total : ∑ B ∈ K, w B = 0)
    (balance : ∀ x : Fin n, ∑ B ∈ K.filter (x ∈ ·), w B = 0)
    (positive : ∃ A ∈ K, 0 < w A) :
    let q := (K.filter fun B => w B < 0).card
    U.card + q ≤ q * q := by
  classical
  let N := K.filter (fun D => w D < 0)
  let M (A : Finset (Fin n)) := K.filter fun D => w D < 0 ∧ (A ∩ D).Nonempty
  have linK (A) (hA : A ∈ K) (B) (hB : B ∈ K) :=
    linear A (mem_union_left _ hA) B (mem_union_left _ hB)
  obtain ⟨A, ha, wa⟩ := positive
  obtain ⟨B, hb, wb, disj⟩ := same_sign_disjoint K w linK total balance ha wa
    (hr.trans (rank A ha))
  have incidentA : A.card ≤ (M A).card := opposite_meeting_count K w linK balance ha wa
  have incidentB : B.card ≤ (M B).card := opposite_meeting_count K w linK balance hb wb
  have inside (C : Finset (Fin n)) : M C ⊆ N := by
    intro D hd
    obtain ⟨hD, hneg, _⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hD, hneg⟩
  let T := M A ∩ M B
  have overlap : A.card + B.card ≤ T.card + N.card := by
    have un : M A ∪ M B ⊆ N := union_subset (inside A) (inside B)
    have upper := card_le_card un
    have eqn := card_union_add_card_inter (M A) (M B)
    change A.card + B.card ≤ (M A ∩ M B).card + N.card
    omega
  have Tin : T ⊆ K := fun _ h => (mem_filter.mp (mem_inter.mp h).1).1
  have UT : Disjoint U T := disjoint_left.mpr (fun D hu ht =>
    disjoint_left.mp separate (Tin ht) hu)
  have sub : U ∪ T ⊆ K ∪ U := by
    intro D hD
    rcases mem_union.mp hD with hu | ht
    · exact mem_union_right _ hu
    · exact mem_union_left _ (Tin ht)
  have hA (D) (h : D ∈ U ∪ T) : (A ∩ D).Nonempty := by
    rcases mem_union.mp h with hu | ht
    · exact hits A ha D hu
    · exact (mem_filter.mp (mem_inter.mp ht).1).2.2
  have hB (D) (h : D ∈ U ∪ T) : (B ∩ D).Nonempty := by
    rcases mem_union.mp h with hu | ht
    · exact hits B hb D hu
    · exact (mem_filter.mp (mem_inter.mp ht).2).2.2
  have slots := Erdos19Packing.two_disjoint_transversals (U ∪ T) A B disj
    (fun C hc D hd => linear C (sub hc) D (sub hd)) hA hB
  rw [card_union_of_disjoint UT] at slots
  exact sharp_reserved_slots (by have := rank A ha; omega) (by have := rank B hb; omega)
    (incidentA.trans (card_le_card (inside A))) (incidentB.trans (card_le_card (inside B)))
    slots overlap

end EFLTrades
