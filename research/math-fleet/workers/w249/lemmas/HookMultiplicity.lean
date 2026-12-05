import BoundaryPartition
import HookFormula

namespace TableauFleet
open OMA.S_mo_270482

theorem countMappedCells {α : Type*} (s : Finset α) (f : α → ℕ) (d : ℕ) :
    (s.val.map f).count d = (s.filter fun a => f a = d).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    by_cases h : f x = d
    · simp [Finset.filter_insert, hx, h, ih, eq_comm]
    · simp [Finset.filter_insert, hx, h, Ne.symm h, ih]

theorem horizontal_iff_not_vertical {μ : YoungDiagram} {m n x : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (hx : x < m+n) :
    x ∈ horizontalPositions μ m n ↔ x ∉ verticalPositions μ m := by
  constructor
  · intro hh hv
    exact (Finset.disjoint_left.mp (positions_disjoint hs)) hv hh
  · intro hv
    have hh : x ∈ verticalPositions μ m ∪ horizontalPositions μ m n := by
      rw [positions_cover hs]
      exact Finset.mem_range.mpr hx
    exact (Finset.mem_union.mp hh).resolve_left hv

theorem rowPosition_inj {μ : YoungDiagram} {m i j : ℕ} (hi : i < m) (hj : j < m)
    (h : rowPosition μ m i = rowPosition μ m j) : i=j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((rowPosition_anti lt hj).ne h.symm).elim
  · exact eq
  · exact ((rowPosition_anti gt hi).ne h).elim

theorem colPosition_inj {μ : YoungDiagram} {m n i j : ℕ}
    (hs : μ.cells ⊆ rectangle m n) (h : colPosition μ m i = colPosition μ m j) : i=j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((colPosition_mono hs lt).ne h).elim
  · exact eq
  · exact ((colPosition_mono hs gt).ne h.symm).elim

theorem boundary_of_hook {μ : YoungDiagram} {m n d i j : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hc : (i,j) ∈ μ) (hd : hookLength μ.cells (i,j) = d) :
    rowPosition μ m i = colPosition μ m j + d := by
  have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hc)).1
  have he := hookLength_position hs hi hc
  have hl := boundary_cell_lt hs hi hc
  omega

theorem count_shape_hooks {μ : YoungDiagram} {m n d : ℕ} (hs : μ.cells ⊆ rectangle m n)
    (hd : 0 < d) :
    (hookMultiset μ.cells).count d =
      ((Finset.range (m+n-d)).filter (fun u =>
        u ∉ verticalPositions μ m ∧ u+d ∈ verticalPositions μ m)).card := by
  rw [hookMultiset,countMappedCells]
  apply Finset.card_bij (fun c _ => colPosition μ m c.2)
  · rintro ⟨i,j⟩ hc
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp hc
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hm)).1
    have hj : j ∈ Finset.range n := (Finset.mem_product.mp (hs hm)).2
    have he := boundary_of_hook hs hm hh
    have hl := rowPosition_lt hs hi
    have hj' : colPosition μ m j ∈ horizontalPositions μ m n :=
      Finset.mem_image.mpr ⟨j,hj,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by change colPosition μ m j < m+n-d; omega), ?_, ?_⟩
    · exact (horizontal_iff_not_vertical hs (colPosition_lt (Finset.mem_range.mp hj))).1 hj'
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,he⟩
  · rintro ⟨i,j⟩ ha ⟨k,l⟩ hb h
    obtain ⟨hai,had⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbi,hbd⟩ := Finset.mem_filter.mp hb
    have eqcol : j=l := colPosition_inj hs h
    have h₁ := boundary_of_hook hs hai had
    have h₂ := boundary_of_hook hs hbi hbd
    have hi : i < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hai)).1
    have hk : k < m := Finset.mem_range.mp (Finset.mem_product.mp (hs hbi)).1
    have eqrow : i=k := rowPosition_inj (μ := μ) hi hk
      (h₁.trans ((congrArg (fun q => colPosition μ m q + d) eqcol).trans h₂.symm))
    exact Prod.ext eqrow eqcol
  · intro u hu
    obtain ⟨hr,hn,hv⟩ := Finset.mem_filter.mp hu
    have hu' := Finset.mem_range.mp hr
    have hhor := (horizontal_iff_not_vertical hs (by omega : u < m+n)).2 hn
    obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hhor
    obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    have hcell : (i,j) ∈ μ := by
      by_contra hno
      have := boundary_missing_lt hi' hno
      omega
    refine ⟨(i,j), Finset.mem_filter.mpr ⟨hcell,?_⟩, hej⟩
    rw [hookLength_position hs hi' hcell,hei,hej]
    omega

end TableauFleet
