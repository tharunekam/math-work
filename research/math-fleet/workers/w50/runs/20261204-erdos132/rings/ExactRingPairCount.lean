import RingInternalRare

namespace Erdos132.ExactRingPairCount

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (cross)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- An embedding on each factor identifies the indexed cross edges with the
actual ordered physical edges of that distance. -/
theorem cross_indexed {α β : Type*} [Fintype α] [Fintype β]
    (f : α ↪ Plane) (g : β ↪ Plane) (d : ℝ) :
    (cross (univ.map f) (univ.map g) d).card =
      ((univ : Finset (α × β)).filter (fun p => dist (f p.1) (g p.2) = d)).card := by
  classical
  symm
  apply card_bij (fun p _ => (f p.1,g p.2))
  · intro p hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_map.mpr ⟨p.1,mem_univ _,rfl⟩,mem_map.mpr ⟨p.2,mem_univ _,rfl⟩⟩,(mem_filter.mp hp).2⟩
  · intro p _ q _ eq
    exact Prod.ext (f.injective (congrArg Prod.fst eq)) (g.injective (congrArg Prod.snd eq))
  · rintro ⟨x,y⟩ h
    obtain ⟨pair,len⟩ := mem_filter.mp h
    obtain ⟨xa,yb⟩ := mem_product.mp pair
    obtain ⟨i,_,rfl⟩ := mem_map.mp xa
    obtain ⟨j,_,rfl⟩ := mem_map.mp yb
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,len⟩,rfl⟩

theorem split_left (A B C : Finset Plane) (disj : Disjoint A B) (d : ℝ) :
    (cross (A∪B) C d).card = (cross A C d).card+(cross B C d).card := by
  classical
  have union : cross (A∪B) C d = cross A C d ∪ cross B C d := by
    ext ⟨x,y⟩
    simp only [cross,mem_filter,mem_product,mem_union]
    tauto
  have separate : Disjoint (cross A C d) (cross B C d) := by
    apply disjoint_left.mpr
    intro p h k
    exact disjoint_left.mp disj (mem_product.mp (mem_filter.mp h).1).1
      (mem_product.mp (mem_filter.mp k).1).1
  rw [union,card_union_of_disjoint separate]

theorem split_right (A B C : Finset Plane) (disj : Disjoint B C) (d : ℝ) :
    (cross A (B∪C) d).card = (cross A B d).card+(cross A C d).card := by
  rw [Erdos132.RingInternalRare.cross_count_comm A (B∪C),split_left B C A disj,
    Erdos132.RingInternalRare.cross_count_comm B A,Erdos132.RingInternalRare.cross_count_comm C A]

/-- At positive distance all diagonal terms are absent. The two cross
orientations contribute one unordered edge per cross pair. -/
theorem union_multiplicity (A B : Finset Plane) (disj : Disjoint A B) {d : ℝ} (positive : 0 < d) :
    pairMultiplicity (A∪B) d = ((cross A A d).card+(cross B B d).card)/2+(cross A B d).card := by
  classical
  let U := A∪B
  have equal : U.offDiag.filter (fun p => dist p.1 p.2 = d) = cross U U d := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨p,len⟩ := mem_filter.mp h
      obtain ⟨xu,yu,_⟩ := mem_offDiag.mp p
      exact mem_filter.mpr ⟨mem_product.mpr ⟨xu,yu⟩,len⟩
    · intro h
      obtain ⟨p,len⟩ := mem_filter.mp h
      obtain ⟨xu,yu⟩ := mem_product.mp p
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨xu,yu,?_⟩,len⟩
      intro xy
      change x=y at xy
      change dist x y=d at len
      rw [xy,dist_self] at len
      exact positive.ne len
  change (U.offDiag.filter (fun p => dist p.1 p.2 = d)).card/2 = _
  rw [equal]
  change (cross (A∪B) (A∪B) d).card/2 = _
  rw [split_left A B (A∪B) disj,split_right A A B disj,split_right B A B disj,
    Erdos132.RingInternalRare.cross_count_comm B A]
  omega

end Erdos132.ExactRingPairCount
#print axioms Erdos132.ExactRingPairCount.cross_indexed
#print axioms Erdos132.ExactRingPairCount.split_left
#print axioms Erdos132.ExactRingPairCount.split_right
#print axioms Erdos132.ExactRingPairCount.union_multiplicity
