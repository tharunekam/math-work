import CircleMultipleObservers
import CirclePlanarSpokeOverlap

namespace Erdos132.CircleSignedGrid
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircleOutlierBudget (spokes spoke_size internal_size selected_palettes comparisons twice_comparisons)
open Erdos132.TwoRingGeometry (spectrum)
open scoped Classical

/-- A set of actual observers supplies at least m/2 spoke values per
observer. Count all those values in the full spectrum, allowing a
uniform overlap I per two observer palettes. -/
theorem spoke_union_budget (A B P : Finset Plane) (sub : B⊆A) (obs : P⊆A)
    (disjoint : Disjoint B P) (o : Plane) (r : ℝ) (circle : ∀b∈B,dist b o=r)
    (away : ∀p∈P,p≠o) (I : ℕ)
    (pair : ∀p∈P,∀q∈P,p≠q → (spokes B p ∩ spokes B q).card≤I) :
    P.card*B.card ≤ 2*(spectrum A).card+P.card^2*I := by
  classical
  by_cases has : P.Nonempty
  · obtain ⟨p,hp⟩ := has
    let T := P.erase p
    have kept (q : Plane) (hq : q∈T) : q∈P := (mem_erase.mp hq).2
    have old (q : Plane) (hq : q∈T) : (spokes B p ∩ spokes B q).card≤I :=
      pair p hp q (kept q hq) (mem_erase.mp hq).1.symm
    have combine := selected_palettes (spokes B p) T (spokes B) I old
      (fun q hq z hz => pair q (kept _ hq) z (kept _ hz))
    have occurs {q : Plane} (hq : q∈P) : spokes B q⊆spectrum A := by
      intro d hd
      obtain ⟨b,hb,eq⟩ := mem_image.mp hd
      have ne : b≠q := fun same => disjoint_left.mp disjoint hb (same.symm ▸ hq)
      exact mem_image.mpr ⟨(b,q),mem_offDiag.mpr ⟨sub hb,obs hq,ne⟩,eq⟩
    have lim : spokes B p ∪ T.biUnion (spokes B) ⊆ spectrum A := by
      intro d hd
      rcases mem_union.mp hd with left|right
      · exact occurs hp left
      · obtain ⟨q,hq,h⟩ := mem_biUnion.mp right
        exact occurs (kept q hq) h
    have global := card_le_card lim
    have sums : (∑q∈T,(spokes B q).card)+(spokes B p).card=∑q∈P,(spokes B q).card :=
      sum_erase_add _ _ hp
    have size : P.card*B.card≤2*(∑q∈P,(spokes B q).card) := calc
      _=∑_q∈P,B.card := by simp
      _≤∑q∈P,2*(spokes B q).card := sum_le_sum (fun q hq => spoke_size B o r circle (away q hq))
      _=_ := by rw [mul_sum]
    have index : T.card+1=P.card := by
      have cut : T.card=P.card-1 := card_erase_of_mem hp
      have npos := card_pos.mpr ⟨p,hp⟩
      omega
    have c : 2*comparisons T.card≤P.card^2 := calc
      _=T.card*(T.card+1) := twice_comparisons T.card
      _≤(T.card+1)*(T.card+1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _=_ := by rw [index,pow_two]
    have cost := Nat.mul_le_mul_right I c
    nlinarith only [combine,global,sums,size,cost]
  · rw [not_nonempty_iff_eq_empty.mp has]
    simp

/-- A single common bound I for all chosen pairs is itself controlled by
the base circle's internal chord count. The empty-pair case uses zero. -/
theorem exists_intersection_bound (B P : Finset Plane) (o : Plane) (r : ℝ) (rp : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) (away : ∀p∈P,p≠o)
    (distinct : ∀p∈P,∀q∈P,p≠q → dist p o≠dist q o) :
    ∃I : ℕ,I^3*B.card^2≤(220:ℕ)^3*(spectrum B).card^4 ∧
      ∀p∈P,∀q∈P,p≠q → (spokes B p ∩ spokes B q).card≤I := by
  classical
  let count (v : Plane×Plane) := (spokes B v.1 ∩ spokes B v.2).card
  let V := P.offDiag.image count
  by_cases nonempty : V.Nonempty
  · let I := V.max' nonempty
    have hit : I∈V := max'_mem _ _
    obtain ⟨⟨p,q⟩,e,eq⟩ := mem_image.mp hit
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp e
    have bound := planar_spoke_overlap B o r rp circle many p q (away p hp) (away q hq)
      (distinct p hp q hq ne)
    change (spokes B p ∩ spokes B q).card=I at eq
    rw [eq] at bound
    refine ⟨I,bound,?_⟩
    intro p hp q hq ne
    exact le_max' V _ (mem_image_of_mem count (mem_offDiag.mpr ⟨hp,hq,ne⟩))
  · refine ⟨0,by simp,?_⟩
    intro p hp q hq ne
    exact (nonempty ⟨_,mem_image_of_mem count (mem_offDiag.mpr ⟨hp,hq,ne⟩)⟩).elim

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.spoke_union_budget
#print axioms Erdos132.CircleSignedGrid.exists_intersection_bound
