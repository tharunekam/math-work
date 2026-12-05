import FormalConjecturesUtil
import Mathlib.Data.Finset.Powerset

/-! Finite deletion of the upper endpoints representing forbidden positive differences. -/

namespace W96FiniteDeletion

private def pairWidth (p : Finset ℕ) : ℕ := 2 * p.sup id - p.sum id

private theorem width_pair {a b : ℕ} (hab : a < b) :
    pairWidth {a,b} = b-a := by
  have hsup : ({a,b} : Finset ℕ).sup id = b := by
    simpa only [Finset.sup_insert, Finset.sup_singleton, id_eq] using max_eq_right hab.le
  have hsum : ({a,b} : Finset ℕ).sum id = a+b := by simp [hab.ne]
  unfold pairWidth
  rw [hsup, hsum]
  omega

/-- The widths of the two-element subsets of a finite set. -/
def positiveGaps (F : Finset ℕ) : Finset ℕ :=
  (Finset.powersetCard 2 F).image pairWidth

theorem mem_positiveGaps {F : Finset ℕ} {g : ℕ} :
    g ∈ positiveGaps F ↔ ∃ a ∈ F, ∃ b ∈ F, a < b ∧ b-a = g := by
  constructor
  · intro hg
    obtain ⟨p, hp, hw⟩ := Finset.mem_image.mp hg
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hc
    have ha := hsub (show a ∈ ({a,b} : Finset ℕ) by simp)
    have hb := hsub (show b ∈ ({a,b} : Finset ℕ) by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, ha, b, hb, h, (width_pair h).symm.trans hw⟩
    · rw [Finset.pair_comm a b] at hw
      exact ⟨b, hb, a, ha, h, (width_pair h).symm.trans hw⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨{a,b}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, width_pair hab⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · have he : z = b := Finset.mem_singleton.mp hz
        exact he.symm ▸ hb
    · simp [hab.ne]

theorem card_positiveGaps_le (F : Finset ℕ) :
    (positiveGaps F).card ≤ F.card.choose 2 := by
  calc
    _ ≤ (Finset.powersetCard 2 F).card := Finset.card_image_le
    _ = _ := Finset.card_powersetCard _ _

/-- At most one upper endpoint per forbidden gap hits all representations, even in an infinite set. -/
theorem upper_endpoints {T : Set ℕ} (hT : IsSidon T) (D : Finset ℕ) :
    ∃ R : Finset ℕ, (R : Set ℕ) ⊆ T ∧ R.card ≤ D.card ∧
      ∀ x ∈ T, ∀ y ∈ T, x < y → y-x ∈ D → y ∈ R := by
  classical
  let occurs (d : ℕ) := ∃ y ∈ T, ∃ x ∈ T, x < y ∧ y-x = d
  let live := D.filter occurs
  have realized (d : live) : occurs d.val := (Finset.mem_filter.mp d.property).2
  let top (d : live) : ℕ := Classical.choose (realized d)
  have spec (d : live) : top d ∈ T ∧ ∃ x ∈ T, x < top d ∧ top d-x = d.val :=
    Classical.choose_spec (realized d)
  let R := live.attach.image top
  refine ⟨R, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hz
    exact (spec d).1
  · calc
      R.card ≤ live.attach.card := Finset.card_image_le
      _ = live.card := by simp
      _ ≤ D.card := Finset.card_le_card (Finset.filter_subset occurs D)
  · intro x hx y hy hxy hD
    have hd : y-x ∈ live := Finset.mem_filter.mpr ⟨hD, y, hy, x, hx, hxy, rfl⟩
    let d : live := ⟨y-x, hd⟩
    obtain ⟨ht, u, hu, hut, he⟩ := spec d
    change top d-u = y-x at he
    have eqn : top d + x = y + u := by omega
    have eqTop : top d = y := by
      rcases hT (top d) ht y hy x hx u hu eqn with h | h <;> omega
    exact Finset.mem_image.mpr ⟨d, Finset.mem_attach _ _, eqTop⟩

/-- Discarding these finitely many upper endpoints avoids every difference of the prescribed prefix. -/
theorem delete_for_prefix {T : Set ℕ} (hT : IsSidon T) (F : Finset ℕ) :
    ∃ R : Finset ℕ, (R : Set ℕ) ⊆ T ∧ R.card ≤ (positiveGaps F).card ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T \ (R : Set ℕ),
        a < b → x < y → b-a ≠ y-x := by
  obtain ⟨R, sub, size, hits⟩ := upper_endpoints hT (positiveGaps F)
  refine ⟨R, sub, size, ?_⟩
  intro a ha b hb x hx y hy hab hxy he
  exact hy.2 (hits x hx y hy.1 hxy (mem_positiveGaps.mpr ⟨a, ha, b, hb, hab, he⟩))

/-- Every positive prefix count loses at most the total number of discarded marks. -/
theorem count_le_after_deletion (T : Set ℕ) (R : Finset ℕ) (x : ℕ) :
    (T ∩ Set.Icc 1 x).ncard ≤ ((T \ (R : Set ℕ)) ∩ Set.Icc 1 x).ncard + R.card := by
  let keep := (T \ (R : Set ℕ)) ∩ Set.Icc 1 x
  have fin : keep.Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have sub : T ∩ Set.Icc 1 x ⊆ keep ∪ (R : Set ℕ) := by
    intro z hz
    by_cases h : z ∈ R
    · exact Or.inr h
    · exact Or.inl ⟨⟨hz.1, h⟩, hz.2⟩
  calc
    _ ≤ (keep ∪ (R : Set ℕ)).ncard := Set.ncard_le_ncard sub (fin.union R.finite_toSet)
    _ ≤ keep.ncard + (R : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = _ := by rw [Set.ncard_coe_finset]

end W96FiniteDeletion
