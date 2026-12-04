/- SPDX-License-Identifier: Apache-2.0
A global maximum X[q] with an existing right neighbor Y[q] at least as
high always gives an exact winning fixed-record triangle.
-/
import W19MiddleHostTurns
import W19HeardPivot
namespace W19MiddleHostTriangle
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19GapSchedule
  W19AlignedPhysicalTrees W19LeafTape W19HeardPivot W19ExactChoices W19ExactWord

theorem realize (P Q S R : List Height) (h j : Height) (align : Q.length=P.length)
    (count : S.length=R.length+1) (big : ∀ t∈P++h::S,val t≤val h) (adj : val h≤val j) :
    ∃ x y z : Tree,
      actual false x=(true,(P++h::S).map val) ∧ actual true x=(true,(P++h::S).map val) ∧
      actual false y=(true,(Q++j::R).map val) ∧ actual true y=(true,(P++h::S).map val) ∧
      actual false z=(true,(Q++j::R).map val) ∧ actual true z=(true,(Q++j::R).map val) ∧
      Ordered (initialWorld x y z) (W19LastHostTurns.startKeys (Q++j::R).length P.length) := by
  let X := P++h::S
  let Y := Q++j::R
  have peakX : peak 0 X=val h := peakAppendPivot P h S big
  have nX : X.length=Y.length+1 := by simp [X,Y,align,count];omega
  have split : ∃ I l,I++[l]=X := by
    cases P with
    | nil => exact splitLast h S
    | cons a p => exact splitLast a (p++h::S)
  obtain ⟨I,l,eq⟩ := split
  have nI : I.length=Y.length := by have e := congrArg List.length eq; simp [nX] at e;exact e
  have maxI : max (peak 0 I) (val l)=val h := by
    calc max (peak 0 I) (val l)=peak 0 (I++[l]) := by simp [peak,List.foldl_append]
         _=val h := by rw [eq,peakX]
  let A : Tape := paint I .second++(l,.both)::paint S .first
  let B : Tape := paint X .second++(j,.first)::paint R .first
  let C : Tape := paint Y .second
  obtain ⟨x,lx,x1,x2⟩ := W19HeardPivot.root P A
  obtain ⟨y,ly,y1,y2⟩ := W19HeardPivot.root Q B
  obtain ⟨z,lz,z1,z2⟩ := W19HeardPivot.root Y C
  have a1 : heard false 0 A=val h::S.map val := by
    rw [show A=_ from rfl,silent false 0 I .second rfl]
    simp [heard,HeaderReader.reads,maxI,onlyHeard false S .first rfl]
  have a2 : heard true 0 A=X.map val := by
    rw [show A=_ from rfl,hearing true I .second rfl,←eq]
    simp [heard,HeaderReader.reads,onlySilent true 0 S .first rfl]
  have b1 : heard false 0 B=val j::R.map val := by
    rw [show B=_ from rfl,silent false 0 X .second rfl]
    simp [heard,HeaderReader.reads,peakX,Nat.max_eq_right adj,onlyHeard false R .first rfl]
  have b2 : heard true 0 B=X.map val := by
    rw [show B=_ from rfl,hearing true X .second rfl]
    simp [heard,HeaderReader.reads,onlySilent true _ R .first rfl]
  have c1 : heard false 0 C=[] := onlySilent false 0 Y .second rfl
  have c2 : heard true 0 C=Y.map val := onlyHeard true Y .second rfl
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [a1] using x1
  · simpa [a2,X] using x2
  · simpa [b1] using y1
  · simpa [b2,X] using y2
  · simpa [c1,Y] using z1
  · simpa [c2,Y] using z2
  · apply W19MiddleHostTurns.ordered P.length Y.length x y z
        (List.replicate S.length .first) (.first::List.replicate R.length .first)
    · simpa [A,(stamp I .second).2,(stamp S .first).2,nI] using lx
    · simpa [B,(stamp X .second).2,(stamp R .first).2,align,nX,List.replicate_succ',List.append_assoc] using ly
    · simpa [C,(stamp Y .second).2] using lz

theorem triangle (g : Family) (P Q S R : List Height) (h j : Height) (align : Q.length=P.length)
    (count : S.length=R.length+1) (big : ∀ t∈P++h::S,val t≤val h) (adj : val h≤val j)
    (hl : g.leftRecord=architectRecord (true,(P++h::S).map val))
    (hr : g.rightRecord=architectRecord (true,(Q++j::R).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := realize P Q S R h j align count big adj
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f o floor win
end W19MiddleHostTriangle
