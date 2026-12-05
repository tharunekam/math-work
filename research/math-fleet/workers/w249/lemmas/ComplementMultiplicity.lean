import HookMultiplicity
import RotatedDiagram

namespace TableauFleet
open OMA.S_mo_270482

theorem count_rotated_hooks {m n d : ℕ} (s : Finset Cell) :
    (hookMultiset (rotComplement m n s)).count d =
      (((rectangle m n) \ s).filter (fun c =>
        hookLength (rotComplement m n s) (rotateCell m n c) = d)).card := by
  rw [hookMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => rotateCell m n c)
  · intro c hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := (rotComplement_mem_iff m n s c).1 hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨rotateCell_mem hr,hn⟩,?_⟩
    rwa [rotateCell_invol hr]
  · intro c hc e he h
    have h₁ := ((rotComplement_mem_iff m n s c).1 (Finset.mem_filter.mp hc).1).1
    have h₂ := ((rotComplement_mem_iff m n s e).1 (Finset.mem_filter.mp he).1).1
    simpa only [rotateCell_invol h₁,rotateCell_invol h₂] using congrArg (rotateCell m n) h
  · intro c hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hm
    have hi : rotateCell m n c ∈ rotComplement m n s := Finset.mem_image.mpr ⟨c,hm,rfl⟩
    exact ⟨rotateCell m n c,Finset.mem_filter.mpr ⟨hi,hh⟩,rotateCell_invol hr⟩

theorem boundary_of_complement_hook {μ : YoungDiagram} {m n d i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hr : (i,j) ∈ rectangle m n)
    (hc : (i,j) ∉ μ) (hd : hookLength (rotComplement m n μ.cells) (rotateCell m n (i,j)) = d) :
    colPosition μ m j = rowPosition μ m i + d := by
  have ⟨hi,hj⟩ : i < m ∧ j < n := (rect_mem_iff m n _).1 hr
  have diff : colPosition μ m j - rowPosition μ m i = d :=
    (complement_hook_position (i := i) (j := j) hs hi hj hc).symm.trans hd
  have ordered : rowPosition μ m i < colPosition μ m j :=
    boundary_missing_lt (i := i) (j := j) hi hc
  omega

theorem count_complement_hooks {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hd : 0 < d) :
    (hookMultiset (rotComplement m n μ.cells)).count d =
      ((Finset.range (m+n-d)).filter (fun u =>
        u ∈ verticalPositions μ m ∧ u+d ∉ verticalPositions μ m)).card := by
  rw [count_rotated_hooks]
  apply Finset.card_bij (fun c _ => rowPosition μ m c.1)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hi,hj⟩ : i < m ∧ j < n := (rect_mem_iff m n _).1 hr
    have he := boundary_of_complement_hook hs hr hn hh
    have hl : colPosition μ m j < m+n := colPosition_lt hj
    have hh' : colPosition μ m j ∈ horizontalPositions μ m n :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change rowPosition μ m i < m+n-d; omega),
      Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩,?_⟩
    rw [← he]
    exact (horizontal_iff_not_vertical hs hl).1 hh'
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hma,hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmb,hdb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hra,hna⟩ := Finset.mem_sdiff.mp hma
    obtain ⟨hrb,hnb⟩ := Finset.mem_sdiff.mp hmb
    have hi : i < m := ((rect_mem_iff m n _).1 hra).1
    have hk : k < m := ((rect_mem_iff m n _).1 hrb).1
    change rowPosition μ m i = rowPosition μ m k at h
    have eqrow : i=k := rowPosition_inj (μ := μ) hi hk h
    have h₁ := boundary_of_complement_hook hs hra hna hda
    have h₂ := boundary_of_complement_hook hs hrb hnb hdb
    have eqcol : j=l := colPosition_inj hs (h₁.trans ((congrArg (· + d) h).trans h₂.symm))
    exact Prod.ext eqrow eqcol
  · intro u hu
    obtain ⟨hr,hv,hn⟩ := Finset.mem_filter.mp hu
    have hu' := Finset.mem_range.mp hr
    have hh := (horizontal_iff_not_vertical hs (by omega : u+d < m+n)).2 hn
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hh
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hno : (i,j) ∉ μ := by
      intro hc
      have := boundary_cell_lt hs hi' hc
      omega
    have hrect := (rect_mem_iff m n (i,j)).2 ⟨hi',hj'⟩
    refine ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrect,hno⟩,?_⟩,hei⟩
    rw [complement_hook_position hs hi' hj' hno,hei,hej]
    omega

end TableauFleet
