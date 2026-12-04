/- SPDX-License-Identifier: Apache-2.0
Crossing two nested host intervals proves the S(q) family at every
positive interior position on genuine winning fixed-record root games.
-/
import W19CrossHostTurns
import W19SharedLeafSpan
import W19LaneSwap
namespace W19CrossHostTriangle
open W19PredictedHeader W19MarkedCuts W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19GapSchedule W19AlignedPhysicalTrees W19LeafTape W19HeardPivot W19SharedLeafSpan W19ExactChoices W19ExactWord

theorem realize (u h v w : Height) (U V S R wholePrefix : List Height)
    (align : U.length=V.length) (size : S.length=R.length) (last : wholePrefix++[w]=u::(U++h::S))
    (aPrefix : ∀ t∈U,val t≤val u) (aTail : ∀ t∈U++h::S,val t≤val h)
    (bPrefix : ∀ t∈v::V,val t≤val w) :
    ∃ (x y z : Tree) (ks : List Key),
      actual false x=(true,(u::(U++h::S)).map val) ∧ actual true x=(true,(u::(U++h::S)).map val) ∧
      actual false y=(true,(v::(V++R)).map val) ∧ actual true y=(true,(u::(U++h::S)).map val) ∧
      actual false z=(true,(v::(V++R)).map val) ∧ actual true z=(true,(v::(V++R)).map val) ∧
      Ordered (initialWorld x y z) ks := by
  let X := u::(U++h::S)
  let Y := v::(V++R)
  obtain ⟨K,j,jEq⟩ := splitLast u U
  obtain ⟨J,e,eEq⟩ := splitLast v V
  have cutTail : ∃ I l,I++[l]=U++h::S := by
    cases U with
    | nil => exact splitLast h S
    | cons a t => exact splitLast a (t++h::S)
  obtain ⟨I,l,lEq⟩ := cutTail
  have nK : K.length=U.length := by simpa using congrArg List.length jEq
  have nJ : J.length=U.length := by simpa [align] using congrArg List.length eEq
  have nI : I.length+1=Y.length := by have n := congrArg List.length lEq;simp [Y,align,size] at n ⊢;omega
  have nW : wholePrefix.length=Y.length := by have n := congrArg List.length last;simp [Y,align,size] at n ⊢;omega
  have maxK : max (peak 0 K) (val j)=val u := by
    rw [endPeak,jEq];change peak (max 0 (val u)) U=val u;rw [Nat.zero_max];exact peakBound aPrefix
  have maxI : max (peak 0 I) (val l)=val h := by rw [endPeak,lEq];exact peakAppendPivot U h S aTail
  have maxJ : max (peak (val w) J) (val e)=val w := by rw [endPeak,eEq];exact peakBound bPrefix
  let A2 := span .second I l (paint S .first)
  let A1 := span .first K j A2
  let A : Tape := (.three,.both)::A1
  let B2 := span .first J e (paint R .first)
  let B : Tape := paint (.three::wholePrefix) .second++(w,.first)::B2
  let C := paint Y .second
  obtain ⟨x,lx,px⟩ := W19LeafTape.realize (ts:=A) (hs:=A1.map Prod.fst) rfl
  have startB : B.map Prod.fst=.three::(wholePrefix++w::(J++e::R)) := by
    simp [B,B2,(stamp (.three::wholePrefix) .second).1,heights,(stamp R .first).1]
  obtain ⟨y,ly,py⟩ := W19LeafTape.realize startB
  obtain ⟨z,lz,z1,z2⟩ := W19HeardPivot.root Y C
  have a2f : heard false 0 A2=val h::S.map val := by
    rw [show A2=_ from rfl,heardOff false .second rfl,maxI,onlyHeard false S .first rfl]
  have a2t : heard true 0 A2=(U++h::S).map val := by
    rw [show A2=_ from rfl,heardOn true .second rfl,lEq,onlySilent true 0 S .first rfl,List.append_nil]
  have a1f : heard false 0 A1=X.map val := by
    rw [show A1=_ from rfl,heardOn false .first rfl,jEq,a2f]
    simp [X]
  have a1t : heard true 0 A1=X.map val := by
    rw [show A1=_ from rfl,heardOff true .first rfl,maxK,a2t];rfl
  have b2f : heard false 0 B2=Y.map val := by
    rw [show B2=_ from rfl,heardOn false .first rfl,eEq,onlyHeard false R .first rfl];simp [Y]
  have b2t : heard true (val w) B2=[val w] := by
    rw [show B2=_ from rfl,heardOff true .first rfl,maxJ,onlySilent true 0 R .first rfl]
  have top : peak 0 (.three::wholePrefix)=3 := threeBound wholePrefix
  have bound3 : val w≤3 := by cases w <;> decide
  have bf : heard false 0 B=3::Y.map val := by
    rw [show B=_ from rfl,silent false 0 (.three::wholePrefix) .second rfl]
    simp [heard,HeaderReader.reads,top,Nat.max_eq_left bound3,b2f]
  have bt : heard true 0 B=3::X.map val := by
    rw [show B=_ from rfl,hearing true (.three::wholePrefix) .second rfl]
    have xv : wholePrefix.map val++[val w]=X.map val := by simpa [X] using congrArg (List.map val) last
    simp [heard,HeaderReader.reads,b2t,xv,show val .three=3 from rfl]
  have c1 : heard false 0 C=[] := onlySilent false 0 Y .second rfl
  have c2 : heard true 0 C=Y.map val := onlyHeard true Y .second rfl
  refine ⟨x,y,W19LaneSwap.flipTree z,W19CrossHostTurns.schedule Y.length U.length I.length,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [px];simp [A,heard,HeaderReader.reads,a1f,W19GapTableDecoder.profile,X]
  · rw [px];simp [A,heard,HeaderReader.reads,a1t,W19GapTableDecoder.profile,X]
  · rw [py,bf];rfl
  · rw [py,bt];rfl
  · rw [W19LaneSwap.profile];simpa [c2,Y] using z2
  · rw [W19LaneSwap.profile];simpa [c1,Y] using z1
  · apply W19CrossHostTurns.ordered Y.length U.length I.length x y (W19LaneSwap.flipTree z)
        (List.replicate S.length .first) (List.replicate R.length .first)
    · simpa [A,A1,A2,masks,(stamp S .first).2,nK] using lx
    · simpa [B,B2,masks,(stamp (.three::wholePrefix) .second).2,(stamp R .first).2,nJ,nW,
        List.replicate_succ',List.append_assoc] using ly
    · rw [W19LaneSwap.masks,lz]
      simp only [C,(stamp Y .second).2,List.map_append,List.map_cons,List.map_replicate,W19LaneSwap.swap]
      rw [←List.replicate_succ',nI]

theorem triangle (g : Family) (u h v w : Height) (U V S R wholePrefix : List Height)
    (align : U.length=V.length) (size : S.length=R.length) (last : wholePrefix++[w]=u::(U++h::S))
    (aPrefix : ∀ t∈U,val t≤val u) (aTail : ∀ t∈U++h::S,val t≤val h)
    (bPrefix : ∀ t∈v::V,val t≤val w)
    (hl : g.leftRecord=architectRecord (true,(u::(U++h::S)).map val))
    (hr : g.rightRecord=architectRecord (true,(v::(V++R)).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,a,b,c,d,e,f,o⟩ := realize u h v w U V S R wholePrefix align size last aPrefix aTail bPrefix
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f o floor win
end W19CrossHostTriangle
