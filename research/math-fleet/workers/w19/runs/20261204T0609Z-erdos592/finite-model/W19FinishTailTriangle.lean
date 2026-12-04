/- SPDX-License-Identifier: Apache-2.0
A positive crossing host in A and an independent B host followed by a
bounded suffix certify the three-owner fixed-record triangle at every length.
-/
import W19FinishTailOwners
import W19PrefixGraft
namespace W19FinishTailTriangle
open W19PredictedHeader W19MarkedCuts W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19GapSchedule W19AlignedPhysicalTrees W19LeafTape W19HeardPivot W19SharedLeafSpan W19ExactChoices W19ExactWord
  W19FinishTailTurns W19FinishTailOwners W19PrefixGraft

theorem certificate (u h v w : Height) (U S P T : List Height)
    (split : P++w::T=u::(U++h::S)) (aPrefix : ∀ t∈U,val t≤val u)
    (aTail : ∀ t∈U++h::S,val t≤val h) (bHost : val v≤val w)
    (bTail : ∀ t∈T,val t≤val v) :
    Certified ((u::(U++h::S)).map val) (List.replicate (U.length+1+S.length) (val v)) := by
  let X := u::(U++h::S)
  obtain ⟨K,j,jEq⟩ := splitLast u U
  have cutTail : ∃ I l,I++[l]=U++h::S := by
    cases U with
    | nil => exact splitLast h S
    | cons a t => exact splitLast a (t++h::S)
  obtain ⟨I,l,lEq⟩ := cutTail
  have nK : K.length=U.length := by simpa using congrArg List.length jEq
  have ni := congrArg List.length lEq
  have ns := congrArg List.length split
  simp at ni ns
  have nI : I.length+1=U.length+1+S.length := by omega
  have nT : P.length+T.length=U.length+1+S.length := by omega
  have maxK : max (peak 0 K) (val j)=val u := by
    rw [endPeak,jEq];change peak (max 0 (val u)) U=val u;rw [Nat.zero_max];exact peakBound aPrefix
  have maxI : max (peak 0 I) (val l)=val h := by rw [endPeak,lEq];exact peakAppendPivot U h S aTail
  let A2 := span .second I l (paint S .first)
  let A1 := span .first K j A2
  let A : Tape := (.three,.both)::A1
  obtain ⟨x,lx,px⟩ := W19LeafTape.realize (ts:=A) (hs:=A1.map Prod.fst) rfl
  have a2f : heard false 0 A2=val h::S.map val := by
    rw [show A2=_ from rfl,heardOff false .second rfl,maxI,onlyHeard false S .first rfl]
  have a2t : heard true 0 A2=(U++h::S).map val := by
    rw [show A2=_ from rfl,heardOn true .second rfl,lEq,onlySilent true 0 S .first rfl,List.append_nil]
  have a1f : heard false 0 A1=X.map val := by
    rw [show A1=_ from rfl,heardOn false .first rfl,jEq,a2f]
    simp [X]
  have a1t : heard true 0 A1=X.map val := by
    rw [show A1=_ from rfl,heardOff true .first rfl,maxK,a2t];rfl
  obtain ⟨y,ly,yf,yt⟩ := bTree P T w v U.length S.length bHost bTail
  obtain ⟨z,lz,zf,zt⟩ := cTree v P.length I.length T.length
  refine ⟨x,y,z,schedule P.length U.length I.length T.length,?_,?_,yf,by simpa [split] using yt,
    by simpa [nI] using zf,by simpa [nT] using zt,?_⟩
  · rw [px];simp [A,heard,HeaderReader.reads,a1f,W19GapTableDecoder.profile,X]
  · rw [px];simp [A,heard,HeaderReader.reads,a1t,W19GapTableDecoder.profile,X]
  · apply ordered _ _ _ _ x y z (List.replicate S.length .first) (List.replicate S.length .first) _ ly lz
    simpa [A,A1,A2,masks,(stamp S .first).2,nK,aMasks,List.append_assoc] using lx

theorem triangle (g : Family) (u h v w : Height) (U S P T : List Height)
    (split : P++w::T=u::(U++h::S)) (aPrefix : ∀ t∈U,val t≤val u)
    (aTail : ∀ t∈U++h::S,val t≤val h) (bHost : val v≤val w)
    (bTail : ∀ t∈T,val t≤val v)
    (hl : g.leftRecord=architectRecord (true,(u::(U++h::S)).map val))
    (hr : g.rightRecord=architectRecord (true,List.replicate (U.length+1+S.length) (val v)))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := certificate u h v w U S P T split aPrefix aTail bHost bTail
  exact W19GapSchedule.triangle g a b c _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19FinishTailTriangle
