import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace Erdos165.PunctureResilientCover

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Any family of nonempty supports avoiding every puncture of size below b
must have at least b labels. Only admitted labels are counted. -/
theorem robust_support_card (F : Finset L) (O : Finset V)
    (S : L → Finset V) (A : L → Prop) [DecidablePred A] (b : ℕ)
    (hrobust : ∀ Y ⊆ O, Y.card < b →
      ∃ i ∈ F, A i ∧ Disjoint (S i) Y)
    (hsub : ∀ i ∈ F, A i → S i ⊆ O)
    (hnon : ∀ i ∈ F, A i → (S i).Nonempty) :
    b ≤ (F.filter A).card := by
  classical
  let T := F.filter A
  have hex (i : {i // i ∈ T}) : ∃ v, v ∈ S i.val := by
    have hi := Finset.mem_filter.mp (show i.val ∈ F.filter A from i.property)
    exact hnon i.val hi.1 hi.2
  let pick (i : {i // i ∈ T}) : V := Classical.choose (hex i)
  have hpick (i : {i // i ∈ T}) : pick i ∈ S i.val :=
    Classical.choose_spec (hex i)
  let Y := T.attach.image pick
  have hY : Y ⊆ O := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hi := Finset.mem_filter.mp (show i.val ∈ F.filter A from i.property)
    exact hsub i.val hi.1 hi.2 (hpick i)
  have hcard : Y.card ≤ T.card := by
    calc
      Y.card ≤ T.attach.card := Finset.card_image_le
      _ = T.card := Finset.card_attach
  by_contra h
  have ht : T.card < b := by
    exact Nat.lt_of_not_ge h
  obtain ⟨i, hi, ha, hd⟩ := hrobust Y hY (lt_of_le_of_lt hcard ht)
  let j : {i // i ∈ T} := ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩⟩
  have hm : pick j ∈ Y := Finset.mem_image.mpr ⟨j, by simp, rfl⟩
  exact (Finset.disjoint_left.mp hd) (hpick j) hm

/-- After a given puncture, count only admitted labels with surviving support. -/
theorem residual_support_card (F : Finset L) (O Y₀ : Finset V)
    (S : L → Finset V) (A : L → Prop) [DecidablePred A] (b : ℕ)
    (hrobust : ∀ Y ⊆ O, Y.card < b →
      ∃ i ∈ F, A i ∧ Disjoint (S i) Y)
    (hsub : ∀ i ∈ F, A i → S i ⊆ O)
    (hnon : ∀ i ∈ F, A i → (S i).Nonempty)
    (hY₀ : Y₀ ⊆ O) :
    b - Y₀.card ≤ (F.filter (fun i => A i ∧ Disjoint (S i) Y₀)).card := by
  classical
  apply robust_support_card F O S (fun i => A i ∧ Disjoint (S i) Y₀)
  · intro Y hY hcard
    have hu : Y₀ ∪ Y ⊆ O := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hY₀ hv
      · exact hY hv
    have hc := Finset.card_union_le Y₀ Y
    obtain ⟨i, hi, ha, hd⟩ := hrobust (Y₀ ∪ Y) hu (by omega)
    refine ⟨i, hi, ⟨ha, ?_⟩, ?_⟩
    · exact Finset.disjoint_left.mpr fun v hv hmem =>
        (Finset.disjoint_left.mp hd) hv (Finset.mem_union.mpr (Or.inl hmem))
    · exact Finset.disjoint_left.mpr fun v hv hmem =>
        (Finset.disjoint_left.mp hd) hv (Finset.mem_union.mpr (Or.inr hmem))
  · intro i hi ha
    exact hsub i hi ha.1
  · intro i hi ha
    exact hnon i hi ha.1

theorem card_biUnion_bound (F : Finset L) (P : L → Finset V) :
    (F.biUnion P).card ≤ ∑ i ∈ F, (P i).card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- A class may have empty coordinate support. Its actual witnesses still
give a weighted puncture certificate if supplied class hitting sets. -/
theorem weighted_class_bound (F : Finset L) (O : Finset V)
    (A : L → Prop) [DecidablePred A] (W : L → Finset (Finset V))
    (P : L → Finset V) (b : ℕ)
    (hrobust : ∀ Y ⊆ O, Y.card < b →
      ∃ i ∈ F, A i ∧ ∃ Z ∈ W i, Disjoint Z Y)
    (hsub : ∀ i ∈ F, A i → P i ⊆ O)
    (hhit : ∀ i ∈ F, A i → ∀ Z ∈ W i, ¬ Disjoint Z (P i)) :
    b ≤ ∑ i ∈ F.filter A, (P i).card := by
  classical
  let T := F.filter A
  let Y := T.biUnion P
  have hY : Y ⊆ O := by
    intro v hv
    obtain ⟨i, hi, hv'⟩ := Finset.mem_biUnion.mp hv
    have hi' := Finset.mem_filter.mp (show i ∈ F.filter A from hi)
    exact hsub i hi'.1 hi'.2 hv'
  have hcard : Y.card ≤ ∑ i ∈ T, (P i).card := card_biUnion_bound T P
  by_contra h
  have ht : (∑ i ∈ T, (P i).card) < b := Nat.lt_of_not_ge h
  obtain ⟨i, hi, ha, Z, hZ, hd⟩ :=
    hrobust Y hY (lt_of_le_of_lt hcard ht)
  have hi' : i ∈ T := Finset.mem_filter.mpr ⟨hi, ha⟩
  apply hhit i hi ha Z hZ
  exact Finset.disjoint_left.mpr fun v hv hv' =>
    (Finset.disjoint_left.mp hd) hv (Finset.mem_biUnion.mpr ⟨i, hi', hv'⟩)

end Erdos165.PunctureResilientCover

#print axioms Erdos165.PunctureResilientCover.robust_support_card
#print axioms Erdos165.PunctureResilientCover.residual_support_card
#print axioms Erdos165.PunctureResilientCover.card_biUnion_bound
#print axioms Erdos165.PunctureResilientCover.weighted_class_bound
