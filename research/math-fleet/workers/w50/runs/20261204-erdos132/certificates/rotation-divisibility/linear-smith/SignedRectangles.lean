import BichromaticDiameter

namespace Erdos132.SignedRectangles

open Finset Erdos132.PlanarGram
open scoped Classical

/-- Between two disjoint sets, at most |U|+|V| U-to-V pairs attain their
largest cross distance. -/
theorem rectangular_max (U V : Finset Plane) (dis : Disjoint U V)
    (d : ℝ) (pos : 0 < d) (upper : ∀ x ∈ U, ∀ y ∈ V, dist x y ≤ d) :
    ((U ×ˢ V).filter (fun e => dist e.1 e.2 = d)).card ≤ U.card+V.card := by
  classical
  let R := (U ×ˢ V).filter (fun e => dist e.1 e.2=d)
  let bit (x : Plane) := decide (x ∈ U)
  have no (x : Plane) (xu : x∈U) (xv : x∈V) : False :=
    disjoint_left.mp dis xu xv
  have separate (x : Plane) (hx : x ∈ U) (y : Plane) (hy : y ∈ V) : bit x ≠ bit y := by
    have hn : y ∉ U := fun h => no y h hy
    simp [bit,hx,hn]
  have bounds (x : Plane) (hx : x ∈ U∪V) (y : Plane) (hy : y ∈ U∪V)
      (ne : bit x ≠ bit y) : dist x y ≤ d := by
    rcases mem_union.mp hx with xu|xv <;> rcases mem_union.mp hy with yu|yv
    · exact False.elim (ne (by simp [bit,xu,yu]))
    · exact upper x xu y yv
    · rw [dist_comm]
      exact upper y yu x xv
    · have xn : x∉U := fun h => no x h xv
      have yn : y∉U := fun h => no y h yv
      exact False.elim (ne (by simp [bit,xn,yn]))
  let T := (U∪V).offDiag.filter (fun e => bit e.1≠bit e.2 ∧ dist e.1 e.2=d)
  have forward (x y : Plane) (he : (x,y)∈R) :
      (x,y) ∈ T ∧ (y,x) ∈ T := by
    obtain ⟨hq,hd⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hq
    have hn := separate x hx y hy
    have xy : x ≠ y := fun eq => hn (congrArg bit eq)
    have xa : x∈U∪V := mem_union_left _ hx
    have ya : y∈U∪V := mem_union_right _ hy
    exact ⟨mem_filter.mpr ⟨mem_offDiag.mpr ⟨xa,ya,xy⟩,hn,hd⟩,
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨ya,xa,Ne.symm xy⟩,Ne.symm hn,(dist_comm _ _).trans hd⟩⟩
  have union_sub : R ∪ R.image Prod.swap ⊆ T := by
    rintro ⟨x,y⟩ he
    rcases mem_union.mp he with he|he
    · exact (forward x y he).1
    · obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp he
      exact eq ▸ (forward a b hab).2
  have apart : Disjoint R (R.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hq
    exact no y (mem_product.mp (mem_filter.mp hp).1).1
      (mem_product.mp (mem_filter.mp he).1).2
  have swap_card : (R.image Prod.swap).card = R.card := by
    apply card_image_of_injective
    intro a b eq
    simpa using congrArg Prod.swap eq
  have count := (card_le_card union_sub).trans
      (BichromaticDiameter.bichromatic_edges (U∪V) bit d pos bounds)
  rw [card_union_of_disjoint apart, swap_card, card_union_of_disjoint dis] at count
  change R.card ≤ U.card+V.card
  omega

#print axioms rectangular_max
end Erdos132.SignedRectangles
