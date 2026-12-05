import HookMultiplicity
import RotatedDiagram

namespace TableauFleet
open OMA.S_mo_270482

theorem content_count_rows {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count d =
      ((Finset.range m).filter (fun i => m-1-i < d ∧ d ≤ rowPosition μ m i)).card := by
  rw [contentMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => c.1)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hc
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hm)).1
    have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hm
    change m+j-i=d at hd
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hi,?_,?_⟩
    · change m-1-i < d
      omega
    · change d ≤ μ.rowLen i + (m-1-i)
      omega
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hma,hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmb,hdb⟩ := Finset.mem_filter.mp hb
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hma)).1
    change i=k at h
    change m+j-i=d at hda
    change m+l-k=d at hdb
    exact Prod.ext h (by omega)
  · intro i hi
    obtain ⟨hm,hlo,hhi⟩ := Finset.mem_filter.mp hi
    have him := Finset.mem_range.mp hm
    unfold rowPosition at hhi
    let j := d+i-m
    have hj : j < μ.rowLen i := by dsimp [j]; omega
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj,?_⟩, rfl⟩
    change m+j-i=d
    dsimp [j]
    omega

theorem threshold_partition {α : Type*} (s : Finset α) (low high : α → ℕ) (d : ℕ)
    (h : ∀ i ∈ s, low i ≤ high i) :
    (s.filter (fun i => low i < d ∧ d ≤ high i)).card +
      (s.filter (fun i => d ≤ low i)).card = (s.filter (fun i => d ≤ high i)).card := by
  classical
  have dis : Disjoint (s.filter (fun i => low i < d ∧ d ≤ high i))
      (s.filter (fun i => d ≤ low i)) := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact (Nat.not_lt_of_ge (Finset.mem_filter.mp hb).2) (Finset.mem_filter.mp ha).2.1
  rw [← Finset.card_union_of_disjoint dis]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hi : i ∈ s
  · have h' := h i hi
    simp only [hi,true_and]
    omega
  · simp [hi]

def emptyRowEnds (m d : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => d ≤ m-1-i)).card

theorem content_and_baseline {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    (contentMultiset m μ.cells).count d + emptyRowEnds m d =
      ((Finset.range m).filter (fun i => d ≤ rowPosition μ m i)).card := by
  rw [content_count_rows hs, emptyRowEnds]
  exact threshold_partition _ _ _ _ (by intro i _; unfold rowPosition; omega)

theorem transpose_subset {μ : YoungDiagram} {m n : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    μ.transpose.cells ⊆ rectangle n m := by
  rintro ⟨j,i⟩ hc
  have h : (i,j) ∈ μ := YoungDiagram.mem_transpose.mp hc
  obtain ⟨hi,hj⟩ := (rect_mem_iff m n _).1 (hs h)
  exact (rect_mem_iff n m _).2 ⟨hj,hi⟩

theorem transpose_position_sum {μ : YoungDiagram} {m n j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hj : j < n) :
    rowPosition μ.transpose n j + colPosition μ m j = m+n-1 := by
  have hb := (bounds_of_rectangle hs).2 j
  simp only [rowPosition, colPosition, YoungDiagram.rowLen_transpose]
  omega

theorem count_vertical_ends {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    ((Finset.range m).filter (fun i => d ≤ rowPosition μ m i)).card =
      ((Finset.range (m+n-d)).filter (fun u => u+d ∈ verticalPositions μ m)).card := by
  apply Finset.card_bij (fun i _ => rowPosition μ m i - d)
  · intro i hi
    obtain ⟨hir,hd⟩ := Finset.mem_filter.mp hi
    have hl := rowPosition_lt hs (Finset.mem_range.mp hir)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨i,hir,by omega⟩⟩
  · intro i hi k hk h
    obtain ⟨hri,hdi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hrk,hdk⟩ := Finset.mem_filter.mp hk
    apply rowPosition_inj (μ := μ) (Finset.mem_range.mp hri) (Finset.mem_range.mp hrk)
    omega
  · intro u hu
    obtain ⟨_,hv⟩ := Finset.mem_filter.mp hu
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,?_⟩ <;> omega

theorem count_horizontal_ends {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n) :
    ((Finset.range n).filter (fun j => d ≤ rowPosition μ.transpose n j)).card =
      ((Finset.range (m+n-d)).filter (fun u => u ∉ verticalPositions μ m)).card := by
  apply Finset.card_bij (fun j _ => colPosition μ m j)
  · intro j hj
    obtain ⟨hjr,hd⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hjr
    have he := transpose_position_sum hs hj'
    have hl : colPosition μ m j < m+n := colPosition_lt hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (horizontal_iff_not_vertical hs hl).1 (Finset.mem_image.mpr ⟨j,hjr,rfl⟩)⟩
  · intro i _ k _ h
    exact colPosition_inj hs h
  · intro u hu
    obtain ⟨hur,hn⟩ := Finset.mem_filter.mp hu
    have hl := Finset.mem_range.mp hur
    have hh := (horizontal_iff_not_vertical hs (by omega : u < m+n)).2 hn
    obtain ⟨j,hjr,he⟩ := Finset.mem_image.mp hh
    have he' := transpose_position_sum hs (Finset.mem_range.mp hjr)
    refine ⟨j,Finset.mem_filter.mpr ⟨hjr,by omega⟩,he⟩

end TableauFleet
