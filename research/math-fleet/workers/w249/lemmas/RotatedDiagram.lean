import HookFormula
import RotateTableau

namespace TableauFleet
open OMA.S_mo_270482

theorem rect_mem_iff (m n : ℕ) (c : Cell) :
    c ∈ rectangle m n ↔ c.1 < m ∧ c.2 < n := by
  constructor
  · intro h
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact ⟨Finset.mem_range.mp hi, Finset.mem_range.mp hj⟩
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩

theorem rotComplement_mem_iff (m n : ℕ) (s : Finset Cell) (c : Cell) :
    c ∈ rotComplement m n s ↔ c ∈ rectangle m n ∧ rotateCell m n c ∉ s := by
  constructor
  · intro hc
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
    have h := Finset.mem_sdiff.mp ha
    exact ⟨rotateCell_mem h.1, by rwa [rotateCell_invol h.1]⟩
  · rintro ⟨hc,hn⟩
    exact Finset.mem_image.mpr ⟨rotateCell m n c,
      Finset.mem_sdiff.mpr ⟨rotateCell_mem hc,hn⟩,rotateCell_invol hc⟩

def complementDiagram (m n : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := rotComplement m n μ.cells
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hle hc
    change (i,j) ∈ rotComplement m n μ.cells at hc
    change (k,l) ∈ rotComplement m n μ.cells
    have h := (rotComplement_mem_iff m n μ.cells _).1 hc
    obtain ⟨hi,hj⟩ := (rect_mem_iff m n _).1 h.1
    have hk : k ≤ i := hle.1
    have hl : l ≤ j := hle.2
    apply (rotComplement_mem_iff m n μ.cells _).2
    refine ⟨(rect_mem_iff m n _).2 ⟨hk.trans_lt hi,hl.trans_lt hj⟩, ?_⟩
    intro hc'
    apply h.2
    exact μ.up_left_mem (Nat.sub_le_sub_left hk _) (Nat.sub_le_sub_left hl _) hc'

theorem complement_subset (m n : ℕ) (μ : YoungDiagram) :
    (complementDiagram m n μ).cells ⊆ rectangle m n :=
  fun c hc => ((rotComplement_mem_iff m n μ.cells c).1 hc).1

private theorem length_eq_of_lt {a b : ℕ} (h : ∀ t, t < a ↔ t < b) : a=b := by
  have h₁ := h a
  have h₂ := h b
  omega

theorem complement_rowLen {m n i : ℕ} {μ : YoungDiagram} (hi : i < m) :
    (complementDiagram m n μ).rowLen (m-1-i) = n-μ.rowLen i := by
  apply length_eq_of_lt
  intro t
  rw [← YoungDiagram.mem_iff_lt_rowLen]
  change (m-1-i,t) ∈ rotComplement m n μ.cells ↔ _
  rw [rotComplement_mem_iff, rect_mem_iff]
  change (m-1-i < m ∧ t < n) ∧ (m-1-(m-1-i),n-1-t) ∉ μ ↔ _
  have he : m-1-(m-1-i) = i := by omega
  rw [he, YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem complement_colLen {m n j : ℕ} {μ : YoungDiagram} (hj : j < n) :
    (complementDiagram m n μ).colLen (n-1-j) = m-μ.colLen j := by
  apply length_eq_of_lt
  intro t
  rw [← YoungDiagram.mem_iff_lt_colLen]
  change (t,n-1-j) ∈ rotComplement m n μ.cells ↔ _
  rw [rotComplement_mem_iff, rect_mem_iff]
  change (t < m ∧ n-1-j < n) ∧ (m-1-t,n-1-(n-1-j)) ∉ μ ↔ _
  have he : n-1-(n-1-j) = j := by omega
  rw [he, YoungDiagram.mem_iff_lt_colLen]
  omega

theorem complement_hook_position {μ : YoungDiagram} {m n i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hi : i < m) (hj : j < n) (hc : (i,j) ∉ μ) :
    hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) =
      colPosition μ m j - rowPosition μ m i := by
  have hrect : (i,j) ∈ rectangle m n := (rect_mem_iff m n _).2 ⟨hi,hj⟩
  have hrot : rotateCell m n (i,j) ∈ (complementDiagram m n μ).cells :=
    Finset.mem_image.mpr ⟨(i,j),Finset.mem_sdiff.mpr ⟨hrect,hc⟩,rfl⟩
  have hri : m-1-i < m := by omega
  have h := hookLength_position (complement_subset m n μ) hri hrot
  change hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) =
    rowPosition (complementDiagram m n μ) m (m-1-i) -
      colPosition (complementDiagram m n μ) m (n-1-j) at h
  rw [h]
  unfold rowPosition colPosition
  rw [complement_rowLen hi, complement_colLen hj]
  have hw := (bounds_of_rectangle hs).1 i
  have hh := (bounds_of_rectangle hs).2 j
  omega

end TableauFleet
