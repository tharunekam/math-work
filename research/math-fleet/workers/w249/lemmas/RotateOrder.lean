import RotateTableau

namespace TableauFleet

open OMA.S_mo_270482

def forwardInCell (a b : Cell) := rowBefore a b ∨ colBefore a b

theorem rotateCell_forward_iff {m n : ℕ} {a b : Cell}
    (ha : a ∈ rectangle m n) (hb : b ∈ rectangle m n) :
    forwardInCell (rotateCell m n a) (rotateCell m n b) ↔ forwardInCell b a := by
  obtain ⟨hai, haj⟩ := Finset.mem_product.mp ha
  obtain ⟨hbi, hbj⟩ := Finset.mem_product.mp hb
  rw [Finset.mem_range] at hai haj hbi hbj
  unfold forwardInCell rowBefore colBefore rotateCell
  dsimp
  omega

def orderedLabels {s : Finset Cell} (L : Labeling s) : Prop :=
  ∀ a b : ↥s, forwardInCell a.val b.val → L a < L b

theorem orderedLabels_iff {s : Finset Cell} (L : Labeling s) :
    orderedLabels L ↔
    (∀ a b : ↥s, a.val.1 = b.val.1 → a.val.2 < b.val.2 → L a < L b) ∧
    (∀ a b : ↥s, a.val.2 = b.val.2 → a.val.1 < b.val.1 → L a < L b) := by
  constructor
  · intro h
    exact ⟨fun a b hab hlt => h a b (Or.inl ⟨hab, hlt⟩),
      fun a b hab hlt => h a b (Or.inr ⟨hab, hlt⟩)⟩
  · rintro ⟨hr, hc⟩ a b (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact hr a b h h'
    · exact hc a b h h'

theorem rotateFilling_ordered_iff (m n : ℕ) (s : Finset Cell)
    (L : Labeling (rectangle m n \ s)) :
    orderedLabels (rotateFilling m n s L) ↔ orderedLabels L := by
  let e := rotateCellsEquiv m n s
  have hc : (rectangle m n \ s).card = (rotComplement m n s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  have edges (a b : ↥(rectangle m n \ s)) :
      forwardInCell (e a).val (e b).val ↔ forwardInCell b.val a.val :=
    rotateCell_forward_iff (Finset.mem_sdiff.mp a.property).1 (Finset.mem_sdiff.mp b.property).1
  have value (a : ↥(rectangle m n \ s)) :
      rotateFilling m n s L (e a) = reverseLabels hc (L a) := by
    change reverseLabels hc (L (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  constructor
  · intro ord a b hab
    have h := ord (e b) (e a) ((edges b a).2 hab)
    rw [value, value] at h
    exact (reverseLabels_lt hc _ _).1 h
  · intro ord a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [value, value]
    exact (reverseLabels_lt hc _ _).2 (ord b a ((edges a b).1 hab))

/-- Rotate a skew standard tableau in the rectangular complement and reverse its labels. -/
def rotateStandardEquiv (m n : ℕ) (s : Finset Cell) :
    StandardTableau (rectangle m n \ s) ≃ StandardTableau (rotComplement m n s) := by
  let e := rotateFilling m n s
  refine ⟨fun t => ⟨e t.val, (orderedLabels_iff _).mp
    ((rotateFilling_ordered_iff m n s t.val).2 ((orderedLabels_iff _).mpr t.property))⟩,
    fun t => ⟨e.symm t.val, ?_⟩, ?_, ?_⟩
  · apply (orderedLabels_iff _).mp
    apply (rotateFilling_ordered_iff m n s _).1
    change orderedLabels (e (e.symm t.val))
    rw [e.apply_symm_apply]
    exact (orderedLabels_iff _).mpr t.property
  · intro t
    exact Subtype.ext (e.symm_apply_apply t.val)
  · intro t
    exact Subtype.ext (e.apply_symm_apply t.val)

end TableauFleet
