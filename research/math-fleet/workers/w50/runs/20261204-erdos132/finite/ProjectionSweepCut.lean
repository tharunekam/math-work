import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Erdos132.ProjectionSweepCut

open Finset
open scoped Classical

/-- Sites in ranks strictly below the cut at m. -/
def leftSites {n : ℕ} {α : Type*} (P : Fin n ≃ α) (m : ℕ) : Finset α :=
  ((univ : Finset (Fin n)).filter (fun i => i.val < m)).map P.toEmbedding

theorem mem_leftSites {n : ℕ} {α : Type*} {P : Fin n ≃ α} {m : ℕ} {x : α} :
    x∈leftSites P m ↔ (P.symm x).val < m := by
  constructor
  · intro hx
    obtain ⟨i,hi,eq⟩ := mem_map.mp hx
    change P i=x at eq
    subst x
    simpa using (mem_filter.mp hi).2
  · intro h
    exact mem_map.mpr ⟨P.symm x,mem_filter.mpr ⟨mem_univ _,h⟩,P.apply_symm_apply x⟩

noncomputable def exits {n : ℕ} {α : Type*} (P Q : Fin n ≃ α) (m : ℕ) : Finset α :=
  leftSites P m \ leftSites Q m

theorem balanced {n : ℕ} {α : Type*} (P Q : Fin n ≃ α) (m : ℕ) :
    (exits P Q m).card=(exits Q P m).card := by
  classical
  apply card_sdiff_comm
  simp only [leftSites,card_map]

/-- Each crossing transports the same number in the two directions. -/
theorem changed_card {n : ℕ} {α : Type*} (P Q : Fin n ≃ α) (m : ℕ) :
    (exits P Q m ∪ exits Q P m).card=2*(exits P Q m).card := by
  classical
  have apart : Disjoint (exits P Q m) (exits Q P m) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [card_union_of_disjoint apart,←balanced P Q m]
  omega

private theorem key_le {n : ℕ} {α β : Type*} [LinearOrder β] {P : Fin n ≃ α}
    {key : α → β} (sorted : Monotone (fun i => key (P i))) {m : ℕ} {x y : α}
    (hx : x∈leftSites P m) (hy : y∉leftSites P m) : key x ≤ key y := by
  have lo := mem_leftSites.mp hx
  have hi : ¬(P.symm y).val < m := fun lt => hy (mem_leftSites.mpr lt)
  have order : P.symm x ≤ P.symm y := by
    change (P.symm x).val ≤ (P.symm y).val
    omega
  simpa using sorted order

/-- Two sites crossing in opposite directions are on the same projection
level. This statement allows tied blocks away from the central cut. -/
theorem crossing_pair {n : ℕ} {α β : Type*} [LinearOrder β] {P Q : Fin n ≃ α}
    {key : α → β} (before : Monotone (fun i => key (P i))) (after : Monotone (fun i => key (Q i)))
    {m : ℕ} {x y : α} (hx : x∈exits P Q m) (hy : y∈exits Q P m) : key x=key y :=
  le_antisymm (key_le before (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).2)
    (key_le after (mem_sdiff.mp hy).1 (mem_sdiff.mp hx).2)

/-- All moved sites of a nonempty middle crossing belong to one geometric
event line, before and after the update. -/
theorem common_key {n : ℕ} {α β : Type*} [LinearOrder β] {P Q : Fin n ≃ α}
    {key : α → β} (before : Monotone (fun i => key (P i))) (after : Monotone (fun i => key (Q i)))
    {m : ℕ} (crossing : (exits P Q m).Nonempty) :
    ∃ b : β, (∀ x∈exits P Q m,key x=b) ∧ (∀ y∈exits Q P m,key y=b) := by
  obtain ⟨x,hx⟩ := crossing
  have count : 0<(exits Q P m).card := by
    rw [←balanced P Q m]
    exact card_pos.mpr ⟨x,hx⟩
  obtain ⟨y,hy⟩ := card_pos.mp count
  exact ⟨key x,fun z hz => (crossing_pair before after hz hy).trans (crossing_pair before after hx hy).symm,
    fun z hz => (crossing_pair before after hx hz).symm⟩

/-- Equal-size samples on opposite sides of the cut certify the full middle
interval. An index with smaller key leaves too few ranks before the cut for
the left sample; the reflected counting argument excludes a larger key. -/
theorem center_from_samples {n : ℕ} {α β : Type*} [LinearOrder β] (P : Fin n ≃ α)
    (key : α → β) (sorted : Monotone (fun i => key (P i))) (m : ℕ) (b : β)
    (E F : Finset α) (size : E.card=F.card)
    (left : ∀ x∈E, (P.symm x).val < m ∧ key x=b) (right : ∀ x∈F, m ≤ (P.symm x).val ∧ key x=b)
    (i : Fin n) (lo : m ≤ i.val+E.card) (hi : i.val < m+E.card) : key (P i)=b := by
  classical
  let index := fun x => (P.symm x).val
  have injective : Function.Injective index := fun _ _ eq => P.symm.injective (Fin.ext eq)
  rcases lt_trichotomy (key (P i)) b with small|same|large
  · have maps : E.image index ⊆ Ioo i.val m := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have data := left x hx
      refine mem_Ioo.mpr ⟨?_,data.1⟩
      by_contra! earlier
      have weak : P.symm x ≤ i := earlier
      have h : key x ≤ key (P i) := by simpa using sorted weak
      exact (not_le_of_gt small) (data.2 ▸ h)
    have bound := card_le_card maps
    rw [card_image_of_injective _ injective,Nat.card_Ioo] at bound
    omega
  · exact same
  · have maps : F.image index ⊆ Ico m i.val := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      have data := right x hx
      refine mem_Ico.mpr ⟨data.1,?_⟩
      by_contra! later
      have weak : i ≤ P.symm x := later
      have h : key (P i) ≤ key x := by simpa using sorted weak
      exact (not_le_of_gt large) (data.2 ▸ h)
    have bound := card_le_card maps
    rw [card_image_of_injective _ injective,Nat.card_Ico] at bound
    omega

theorem protected_center_on_both_sides {n : ℕ} {α β : Type*} [LinearOrder β] {P Q : Fin n ≃ α}
    (key : α → β) (before : Monotone (fun i => key (P i))) (after : Monotone (fun i => key (Q i)))
    (m : ℕ) (nonempty : (exits P Q m).Nonempty) :
    ∃ b : β, ∀ i : Fin n, m ≤ i.val+(exits P Q m).card → i.val < m+(exits P Q m).card →
      key (P i)=b ∧ key (Q i)=b := by
  obtain ⟨b,exiting,entering⟩ := common_key before after nonempty
  have ranks (S T : Fin n ≃ α) {x : α} (hx : x∈exits S T m) :
      (S.symm x).val < m ∧ m ≤ (T.symm x).val :=
    ⟨mem_leftSites.mp (mem_sdiff.mp hx).1, Nat.le_of_not_lt (fun h => (mem_sdiff.mp hx).2 (mem_leftSites.mpr h))⟩
  have same := balanced P Q m
  refine ⟨b,?_⟩
  intro i lo hi
  constructor
  · exact center_from_samples P key before m b _ _ same
      (fun x hx => ⟨(ranks P Q hx).1,exiting x hx⟩)
      (fun x hx => ⟨(ranks Q P hx).2,entering x hx⟩) i lo hi
  · exact center_from_samples Q key after m b _ _ same.symm
      (fun x hx => ⟨(ranks Q P hx).1,entering x hx⟩)
      (fun x hx => ⟨(ranks P Q hx).2,exiting x hx⟩) i (same ▸ lo) (same ▸ hi)

end Erdos132.ProjectionSweepCut

#print axioms Erdos132.ProjectionSweepCut.balanced
#print axioms Erdos132.ProjectionSweepCut.changed_card
#print axioms Erdos132.ProjectionSweepCut.crossing_pair
#print axioms Erdos132.ProjectionSweepCut.common_key

#print axioms Erdos132.ProjectionSweepCut.protected_center_on_both_sides
