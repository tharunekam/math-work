/- SPDX-License-Identifier: Apache-2.0
Realize U(p) for every interior host, with actual physical trees, three
initial pairs, six profiles, and a certified chronological finish.
The two nesting families were described in earlier HeightThreeGame notes;
this is a direct Lean implementation of the U(p) in NESTING.md.
-/
import W19ReverseCrossHostTurns
import W19SharedLeafSpan
namespace W19ReverseCrossHostTriangle
open W19PredictedHeader W19MarkedCuts W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
  W19GapSchedule W19AlignedPhysicalTrees W19LeafTape W19HeardPivot W19SharedLeafSpan W19ExactChoices W19ExactWord
noncomputable section

/-- p=|P|, with one or more gaps after the host h. The first X height is
u, the final X height is w, and the corresponding nonempty Y suffix is T++[v]. -/
theorem realize (u h w v : Height) (P Q S T xt : List Height)
    (align : P.length=Q.length) (size : S.length=T.length)
    (head : P++h::(S++[w])=u::xt)
    (suffix : ∀ a∈S,val a≤val w) (beforeLast : ∀ a∈P++h::S,val a≤val h)
    (rightSuffix : ∀ a∈T++[v],val a≤val u) :
    ∃ (x y z : Tree) (ks : List Key),
      actual false x=(true,(P++h::(S++[w])).map val) ∧ actual true x=(true,(P++h::(S++[w])).map val) ∧
      actual false y=(true,(Q++T++[v]).map val) ∧ actual true y=(true,(P++h::(S++[w])).map val) ∧
      actual false z=(true,(Q++T++[v]).map val) ∧ actual true z=(true,(Q++T++[v]).map val) ∧
      Ordered (initialWorld x y z) ks := by
  let Y := Q++T++[v]
  have split : ∃ I j,I++[j]=P++h::S := by
    cases P with
    | nil => exact splitLast h S
    | cons a p => exact splitLast a (p++h::S)
  obtain ⟨I,j,ij⟩ := split
  have klen : I.length+1=Y.length := by
    have len := congrArg List.length ij
    simp [Y,align,size] at len ⊢
    omega
  have xlen : xt.length=Y.length := by
    have len := congrArg List.length head
    simp [Y,align,size] at len ⊢
    omega
  have maxI : max (peak 0 I) (val j)=val h := by rw [endPeak,ij];exact peakAppendPivot P h S beforeLast
  have maxS : max (peak 0 S) (val w)=val w := by
    rw [endPeak]
    exact peakAppendPivot S w [] (fun a ha=>by
      rw [List.mem_append,List.mem_singleton] at ha
      rcases ha with hs|rfl
      · exact suffix _ hs
      · exact le_rfl)
  have maxT : max (peak 0 (T++[v])) (val u)=val u := by
    rw [endPeak]
    exact peakAppendPivot (T++[v]) u [] (fun a ha=>by
      rw [List.mem_append,List.mem_singleton] at ha
      rcases ha with inT|rfl
      · exact rightSuffix a inT
      · exact le_rfl)
  let a2 := span .first S w []
  let a1 := span .second I j a2
  let b1 : Tape := paint (T++[v]) .first ++ (u,.second)::paint xt .second
  let c1 := paint Y .second
  obtain ⟨x,hx,xab,xac⟩ := W19HeardPivot.root P a1
  obtain ⟨y,hy,yab,ybc⟩ := W19HeardPivot.root Q b1
  obtain ⟨z,hz,zac,zbc⟩ := W19HeardPivot.root Y c1
  have a2ab : heard false 0 a2=(S++[w]).map val := by
    rw [show a2=_ from rfl,heardOn false .first rfl];simp [heard]
  have a2ac : heard true 0 a2=[val w] := by
    rw [show a2=_ from rfl,heardOff true .first rfl,maxS];rfl
  have a1ab : heard false 0 a1=val h::(S++[w]).map val := by
    rw [show a1=_ from rfl,heardOff false .second rfl,maxI,a2ab]
  have a1ac : heard true 0 a1=(P++h::S).map val++[val w] := by
    rw [show a1=_ from rfl,heardOn true .second rfl,ij,a2ac]
  have b1ab : heard false 0 b1=(T++[v]).map val := by
    rw [show b1=_ from rfl,hearing false (T++[v]) .first rfl]
    simp [heard,HeaderReader.reads,onlySilent false _ xt .second rfl]
  have b1bc : heard true 0 b1=(u::xt).map val := by
    rw [show b1=_ from rfl,silent true 0 (T++[v]) .first rfl]
    simp [heard,HeaderReader.reads,maxT,onlyHeard true xt .second rfl]
  have c1ac : heard false 0 c1=[] := onlySilent false 0 Y .second rfl
  have c1bc : heard true 0 c1=Y.map val := onlyHeard true Y .second rfl
  refine ⟨x,y,z,W19ReverseCrossHostTurns.schedule P.length I.length S.length Y.length,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [xab,a1ab]
  · simp [xac,a1ac,List.append_assoc]
  · simp [yab,b1ab,List.append_assoc]
  · rw [ybc,b1bc,head]
  · simp [zac,c1ac,Y]
  · exact zbc.trans (congrArg (fun ts=> (true,ts)) c1bc)
  · apply W19ReverseCrossHostTurns.ordered
    · simpa [a1,a2,masks] using hx
    · have same : List.replicate Y.length HeaderReader.second++[.second]=.second::List.replicate Y.length .second := by
        rw [←List.replicate_succ',List.replicate_succ]
      simpa [b1,same,(stamp (T++[v]) .first).2,(stamp xt .second).2,align,size,xlen,List.replicate_succ',
        List.append_assoc] using hy
    · simpa [c1,(stamp Y .second).2,←klen,List.replicate_succ] using hz

theorem triangle (g : Family) (u h w v : Height) (P Q S T xt : List Height)
    (align : P.length=Q.length) (size : S.length=T.length) (head : P++h::(S++[w])=u::xt)
    (suffix : ∀ a∈S,val a≤val w) (beforeLast : ∀ a∈P++h::S,val a≤val h)
    (rightSuffix : ∀ a∈T++[v],val a≤val u)
    (hl : g.leftRecord=architectRecord (true,(P++h::(S++[w])).map val))
    (hr : g.rightRecord=architectRecord (true,(Q++T++[v]).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,ab,ac,ba,bc,ca,cb,order⟩ := realize u h w v P Q S T xt align size head suffix beforeLast rightSuffix
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr ab ac ba bc ca cb order floor win
end
end W19ReverseCrossHostTriangle
