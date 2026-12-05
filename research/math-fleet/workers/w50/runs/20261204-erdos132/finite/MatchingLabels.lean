import OddScarceCore

namespace Erdos132.MatchingLabels

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane)
open Erdos132.OddScarceCore (MatchingOn)

private def Incident (A : Finset Plane) (d : ℝ) (p : Plane × Plane) : Prop :=
  p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 = d

private theorem reverse {A : Finset Plane} {d : ℝ} {p : Plane × Plane}
    (h : Incident A d p) : Incident A d p.swap :=
  ⟨h.2.1,h.1,h.2.2.1.symm,(dist_comm p.2 p.1).trans h.2.2.2⟩

private theorem first_determines {A : Finset Plane} {d : ℝ} (hm : MatchingOn A d)
    {p q : Plane × Plane} (hp : Incident A d p) (hq : Incident A d q)
    (same : p.1=q.1) : p=q := by
  apply Prod.ext same
  exact hm p.1 hp.1 p.2 hp.2.1 q.2 hq.2.1 hp.2.2.1 (same.symm ▸ hq.2.2.1)
    hp.2.2.2 (same.symm ▸ hq.2.2.2)

private def ends (p : Plane × Plane) (b : Bool) := if b then p.2 else p.1

/-- A distance class that is a matching and has k unordered pairs has
2k distinct endpoints, paired by the Boolean coordinate. Every geometric
edge of that length is one of the enumerated pairs, in one orientation. -/
theorem number_edges {A : Finset Plane} {d : ℝ} {k : ℕ}
    (hm : MatchingOn A d) (size : pairMultiplicity A d=k) :
    ∃ g : (Fin k × Bool) ↪ Plane,
      (∀ ib, g ib ∈ A) ∧
      (∀ i, dist (g (i,false)) (g (i,true)) = d) ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (dist x y=d ↔ ∃ i, (g (i,false)=x ∧ g (i,true)=y) ∨
                             (g (i,false)=y ∧ g (i,true)=x)) := by
  classical
  obtain ⟨F,count,dis,split⟩ := Erdos132.ScarceColourCover.orient A d
  have good (p : F) : Incident A d p.val := by
    have pair := mem_union_left (F.image Prod.swap) p.property
    rw [split] at pair
    obtain ⟨edge,value⟩ := mem_filter.mp pair
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp edge
    exact ⟨hx,hy,ne,value⟩
  have opposite (p q : F) (same : p.val.1=q.val.2) : False := by
    have eq := first_determines hm (good p) (reverse (good q)) same
    exact (disjoint_left.mp dis p.property) (mem_image.mpr ⟨q.val,q.property,eq.symm⟩)
  let order : Fin k ≃ F := (Finset.equivFinOfCardEq (count.trans size)).symm
  let g : (Fin k × Bool) ↪ Plane :=
    ⟨fun ib => ends (order ib.1).val ib.2,by
      rintro ⟨i,b⟩ ⟨j,c⟩ same
      cases b <;> cases c
      · exact Prod.ext (order.injective (Subtype.ext (first_determines hm (good _) (good _) same))) rfl
      · exact (opposite (order i) (order j) same).elim
      · exact (opposite (order j) (order i) same.symm).elim
      · have reversed := first_determines hm (reverse (good (order i))) (reverse (good (order j))) same
        exact Prod.ext (order.injective (Subtype.ext (Prod.swap_injective reversed))) rfl⟩
  refine ⟨g,?_,?_,?_⟩
  · rintro ⟨i,b⟩
    cases b
    · exact (good (order i)).1
    · exact (good (order i)).2.1
  · intro i
    exact (good (order i)).2.2.2
  · intro x hx y hy ne
    constructor
    · intro value
      have member : (x,y) ∈ F ∪ F.image Prod.swap := by
        rw [split]
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,ne⟩,value⟩
      rcases mem_union.mp member with forward | backward
      · obtain ⟨i,hi⟩ := order.surjective ⟨(x,y),forward⟩
        have e := congrArg Subtype.val hi
        exact ⟨i,Or.inl ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩⟩
      · obtain ⟨⟨z,w⟩,inF,pair⟩ := mem_image.mp backward
        change (w,z)=(x,y) at pair
        have coordinates := Prod.mk.inj pair
        obtain ⟨i,hi⟩ := order.surjective ⟨(z,w),inF⟩
        have e := congrArg Subtype.val hi
        exact ⟨i,Or.inr ⟨(congrArg Prod.fst e).trans coordinates.2,
          (congrArg Prod.snd e).trans coordinates.1⟩⟩
    · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact (good (order i)).2.2.2
      · exact (reverse (good (order i))).2.2.2

end Erdos132.MatchingLabels
#print axioms Erdos132.MatchingLabels.number_edges
