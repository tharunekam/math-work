/- SPDX-License-Identifier: Apache-2.0
The other middle nest: the globally greatest X[q] and preceding Y[q-1]
with Y[q-1] ≥ X[q] always give an exact winning fixed-record triangle.
-/
import W19LeftHostTurns
import W19LaneSwap
import W19MiddleHostTriangle
namespace W19LeftHostTriangle
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19GapSchedule
  W19AlignedPhysicalTrees W19LeafTape W19HeardPivot W19ExactChoices W19ExactWord

theorem realize (P Q S R : List Height) (h j : Height) (align : P.length=Q.length+1)
    (count : S.length=R.length) (big : ∀ t∈P++h::S,val t≤val h) (adj : val h≤val j) :
    ∃ x y z : Tree,
      actual false x=(true,(P++h::S).map val) ∧ actual true x=(true,(P++h::S).map val) ∧
      actual false y=(true,(Q++j::R).map val) ∧ actual true y=(true,(P++h::S).map val) ∧
      actual false z=(true,(Q++j::R).map val) ∧ actual true z=(true,(Q++j::R).map val) ∧
      Ordered (initialWorld x y z) (W19PrefixMaskTurns.pad (W19FirstHostTurns.itinerary (Q++j::R).length) P.length) := by
  let X := P++h::S
  let Y := Q++j::R
  have peakX : peak 0 X=val h := peakAppendPivot P h S big
  have nX : X.length=Y.length+1 := by simp [X,Y,align,count];omega
  have split : ∃ I l,I++[l]=X := by
    cases P with
    | nil => exact splitLast h S
    | cons a p => exact splitLast a (p++h::S)
  obtain ⟨I,l,eq⟩ := split
  have nI : I.length=Y.length := by have e := congrArg List.length eq;simp [nX] at e;exact e
  have maxI : max (peak 0 I) (val l)=val h := by
    calc max (peak 0 I) (val l)=peak 0 (I++[l]) := by simp [peak,List.foldl_append]
         _=val h := by rw [eq,peakX]
  have bound (t : Height) (ht : t∈I++[l]) : val t≤val j := by
    rw [eq] at ht
    exact (big t ht).trans adj
  have carryJ : peak (val j) I=val j := peakBound (fun t ht => bound t (by simp [ht]))
  have lj : val l≤val j := bound l (by simp)
  have j3 : val j≤3 := by cases j <;> decide
  let A : Tape := paint I .second++(l,.both)::paint S .first
  let H : Tape := paint I .second++(l,.both)::paint R .first
  let B : Tape := paint (.three::Q) .first++(j,.second)::H
  let C : Tape := paint Y .second
  obtain ⟨x,lx,x1,x2⟩ := W19HeardPivot.root P A
  obtain ⟨z,lz,z1,z2⟩ := W19HeardPivot.root Y C
  have startB : B.map Prod.fst=.three::(Q++j::(I++l::R)) := by
    simp [B,H,(stamp (.three::Q) .first).1,(stamp I .second).1,(stamp R .first).1]
  obtain ⟨y,ly,yp⟩ := W19LeafTape.realize startB
  have a1 : heard false 0 A=val h::S.map val := by
    rw [show A=_ from rfl,silent false 0 I .second rfl]
    simp [heard,HeaderReader.reads,maxI,onlyHeard false S .first rfl]
  have a2 : heard true 0 A=X.map val := by
    rw [show A=_ from rfl,hearing true I .second rfl,←eq]
    simp [heard,HeaderReader.reads,onlySilent true 0 S .first rfl]
  have h1 : heard false (val j) H=val j::R.map val := by
    rw [show H=_ from rfl,silent false (val j) I .second rfl]
    simp [heard,HeaderReader.reads,carryJ,Nat.max_eq_left lj,onlyHeard false R .first rfl]
  have h2 : heard true 0 H=X.map val := by
    rw [show H=_ from rfl,hearing true I .second rfl,←eq]
    simp [heard,HeaderReader.reads,onlySilent true 0 R .first rfl]
  have b1 : heard false 0 B=3::Y.map val := by
    rw [show B=_ from rfl,hearing false (.three::Q) .first rfl]
    simp [Y,heard,HeaderReader.reads,h1,show val .three=3 from rfl]
  have top : peak 0 (.three::Q)=3 := threeBound Q
  have b2 : heard true 0 B=3::X.map val := by
    rw [show B=_ from rfl,silent true 0 (.three::Q) .first rfl]
    simp [heard,HeaderReader.reads,top,Nat.max_eq_left j3,h2]
  have c1 : heard false 0 C=[] := onlySilent false 0 Y .second rfl
  have c2 : heard true 0 C=Y.map val := onlyHeard true Y .second rfl
  refine ⟨x,y,W19LaneSwap.flipTree z,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [a1] using x1
  · simpa [a2,X] using x2
  · rw [yp,b1];rfl
  · rw [yp,b2];rfl
  · rw [W19LaneSwap.profile];simpa [c2,Y] using z2
  · rw [W19LaneSwap.profile];simpa [c1,Y] using z1
  · apply W19LeftHostTurns.ordered P.length Y.length x y (W19LaneSwap.flipTree z)
        (List.replicate S.length .first) (List.replicate R.length .first)
    · simpa [A,(stamp I .second).2,(stamp S .first).2,nI] using lx
    · have slide : HeaderReader.second::List.replicate Y.length .second=List.replicate Y.length .second++[.second] :=
        (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)
      rw [ly]
      simp only [B,H,List.map_append,List.map_cons,(stamp (.three::Q) .first).2,
        (stamp I .second).2,(stamp R .first).2,List.length_cons,nI,align]
      have endEq := congrArg (fun t => t++ .both::List.replicate R.length HeaderReader.first) slide
      apply congrArg (List.append _)
      simpa only [List.cons_append,List.append_assoc,List.nil_append] using endEq
    · rw [W19LaneSwap.masks,lz]
      simp [C,(stamp Y .second).2,W19LaneSwap.swap]

theorem triangle (g : Family) (P Q S R : List Height) (h j : Height) (align : P.length=Q.length+1)
    (count : S.length=R.length) (big : ∀ t∈P++h::S,val t≤val h) (adj : val h≤val j)
    (hl : g.leftRecord=architectRecord (true,(P++h::S).map val))
    (hr : g.rightRecord=architectRecord (true,(Q++j::R).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := realize P Q S R h j align count big adj
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f o floor win
end W19LeftHostTriangle
