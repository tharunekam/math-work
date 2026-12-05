import BlockerIncidences
import ForcedMobile

open Finset

namespace Erdos19Packing

/-- In a failed deletion coloring every color blocks x. The uniquely
    blocking members are themselves forced to meet every color. -/
theorem mobile_family {n : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) (hx : x ∈ K)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (bad : ¬ ∃ d : K → Fin n, ∀ A B : K, A ≠ B →
      (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    let T := (K.erase x).filter (fun a => (x ∩ a).Nonempty)
    (∀ i : Fin n, ∃ a ∈ T, c a = i) ∧ n ≤ T.card ∧
      ∃ S ⊆ T, 2 * n ≤ S.card + T.card ∧
        ∀ y ∈ S, (∀ i : Fin n, ∃ a ∈ K.erase x, c a = i ∧ (y ∩ a).Nonempty) ∧
          n ≤ ((K.erase x).filter (fun a => (y ∩ a).Nonempty)).card := by
  classical
  let T := (K.erase x).filter (fun a => (x ∩ a).Nonempty)
  let B (i : Fin n) := T.filter (fun a => c a = i)
  let J := (univ : Finset (Fin n)).filter (fun i => (B i).card = 1)
  let S := J.biUnion B
  have hit (i : Fin n) : ∃ a ∈ T, c a = i := by
    by_contra none
    apply bad
    apply fill_free_deletion_color K x c old i
    intro a ha ax col
    by_contra hd
    exact none ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨ax, ha⟩,
      not_disjoint_iff_nonempty_inter.mp hd⟩, col⟩
  have Tcolors : (univ : Finset (Fin n)) ⊆ T.image c := by
    intro i hi
    obtain ⟨a,ha,hc⟩ := hit i
    exact mem_image.mpr ⟨a,ha,hc⟩
  have bigT : n ≤ T.card := by
    simpa only [card_univ, Fintype.card_fin] using
      ((card_le_card Tcolors).trans (card_image_le : (T.image c).card ≤ T.card))
  have apart (i j : Fin n) (ne : i ≠ j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro a hi hj
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have many : 2 * n ≤ J.card + T.card := by
    have q := unique_blocker_count (univ : Finset (Fin n)) B T (by
      intro i hi
      obtain ⟨a,ha,hc⟩ := hit i
      exact ⟨a, mem_filter.mpr ⟨ha,hc⟩⟩)
      (fun i _ j _ ne => apart i j ne) (fun _ _ => filter_subset _ _)
    simpa only [card_univ, Fintype.card_fin] using q
  have sizeS : S.card = J.card := by
    calc
      _ = ∑ i ∈ J, (B i).card := card_biUnion (fun i _ j _ ne => apart i j ne)
      _ = ∑ _i ∈ J, (1 : ℕ) := sum_congr rfl (fun _ hi => (mem_filter.mp hi).2)
      _ = _ := by simp
  have sub : S ⊆ T := by
    intro y hy
    obtain ⟨i, _, hYi⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hYi).1
  have countS : 2 * n ≤ S.card + T.card := by rw [sizeS]; exact many
  refine ⟨hit, bigT, S, sub, countS, ?_⟩
  intro y hy
  obtain ⟨i, hi, hYi⟩ := mem_biUnion.mp hy
  obtain ⟨hYT, hci⟩ := mem_filter.mp hYi
  obtain ⟨hY, v, hv⟩ := mem_filter.mp hYT
  apply forced_hits_mobile K x y c hx hY ⟨v, (mem_inter.mp hv).2⟩ old _ bad
  intro a ha ax ay col
  by_contra hd
  have hai : a ∈ B i := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ax,ha⟩,
    not_disjoint_iff_nonempty_inter.mp hd⟩, col.trans hci⟩
  exact ay (card_le_one.mp (show (B i).card ≤ 1 from (mem_filter.mp hi).2.le) a hai y hYi)

end Erdos19Packing
