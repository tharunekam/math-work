/- SPDX-License-Identifier: Apache-2.0
Physical trees for the four alternating host segments of the five-phase
flat-right construction. Every projection is an exact gap profile.
-/
import W19FlatFiveTurns
import W19SharedLeafSpan
import W19LaneSwap
namespace W19FlatFiveOwners
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19GapTableDecoder W19GapSchedule
  W19AlignedPhysicalTrees W19LeafTape W19SharedLeafSpan W19HeardPivot W19FlatFiveTurns

structure Part where
  pre : List Height
  last : Height

def Part.all (p : Part) := p.pre++[p.last]
def Part.maximum (p : Part) := max (peak 0 p.pre) (val p.last)
def Part.tape (p : Part) (r : HeaderReader) (post : Tape) := span r p.pre p.last post

def firstView (p q r s : Part) (tail : List Height) :=
  p.all.map val++q.maximum::(r.all.map val++s.maximum::tail.map val)
def secondView (p q r s : Part) :=
  p.maximum::(q.all.map val++r.maximum::s.all.map val)

theorem aTree (p q r s : Part) (tail : List Height) :
    ∃ x : Tree, leavesOf x=aMasks p.pre.length q.pre.length r.pre.length s.pre.length++
        List.replicate tail.length .first ∧
      actual false x=(true,firstView p q r s tail) ∧ actual true x=(true,secondView p q r s) := by
  let body := p.tape .first (q.tape .second (r.tape .first (s.tape .second (paint tail .first))))
  let tape : Tape := (.three,.both)::body
  obtain ⟨x,ls,views⟩ := W19LeafTape.realize (ts:=tape) (hs:=body.map Prod.fst) rfl
  refine ⟨x,?_,?_,?_⟩
  · simpa [tape,body,Part.tape,masks,(stamp tail .first).2,aMasks,List.append_assoc] using ls
  · rw [views]
    simp only [tape,heard,HeaderReader.reads,if_true,Nat.zero_max]
    change (true,heard false 0 body)=_
    simp only [body,Part.tape,heardOn false .first rfl,heardOff false .second rfl,onlyHeard false tail .first rfl]
    rfl
  · rw [views]
    simp only [tape,heard,HeaderReader.reads,if_true,Nat.zero_max]
    change (true,heard true 0 body)=_
    simp only [body,Part.tape,heardOff true .first rfl,heardOn true .second rfl,onlySilent true 0 tail .first rfl,List.append_nil]
    rfl

def ones (n : ℕ) := List.replicate n Height.one

private theorem peakOnes (k : ℕ) (hk : 1≤k) (n : ℕ) : peak k (ones n)=k := by
  apply peakBound
  intro x hx
  obtain rfl := List.eq_of_mem_replicate hx
  exact hk

theorem bTree (early : List Height) (w : Height) (p r e : ℕ) :
    ∃ y : Tree, leavesOf y=bMasks early.length p r++List.replicate e .first ∧
      actual false y=(true,List.replicate (p+r+e+3) 1) ∧
      actual true y=(true,early.map val++[val w,1]) := by
  let R := span .first (ones r) .one (paint (ones e) .first)
  let P := span .first (ones p) .one ((.one,.first)::R)
  let tape : Tape := paint (.three::early) .second++(w,.first)::P
  have starts : tape.map Prod.fst=.three::(early++w::P.map Prod.fst) := by
    simp [tape,(stamp (.three::early) .second).1]
  obtain ⟨y,ls,views⟩ := W19LeafTape.realize starts
  have w1 : 1≤val w := by cases w <;> decide
  have w3 : val w≤3 := by cases w <;> decide
  have rt : heard true 1 R=[1] := by
    rw [show R=_ from rfl,heardOff true .first rfl,peakOnes 1 le_rfl,onlySilent true 0 (ones e) .first rfl];rfl
  have pt : heard true (val w) P=[val w,1] := by
    rw [show P=_ from rfl,heardOff true .first rfl,peakOnes _ w1]
    simp [heard,HeaderReader.reads,show val .one=1 from rfl,Nat.max_eq_left w1,rt]
  have rf : heard false 0 R=List.replicate (r+1+e) 1 := by
    rw [show R=_ from rfl,heardOn false .first rfl,onlyHeard false (ones e) .first rfl]
    simp [ones,List.replicate_add,List.append_assoc,val]
  have pf : heard false 0 P=List.replicate (p+r+e+3) 1 := by
    rw [show P=_ from rfl,heardOn false .first rfl]
    have len : p+r+e+3=p+1+1+(r+1+e) := by omega
    simp [ones,heard,HeaderReader.reads,rf,len,List.replicate_add,List.append_assoc,val]
  refine ⟨y,?_,?_,?_⟩
  · simpa [tape,P,R,masks,(stamp (.three::early) .second).2,(stamp (List.replicate e Height.one) .first).2,ones,
      bMasks,List.replicate_succ',List.append_assoc] using ls
  · rw [views,show tape=_ from rfl,silent false 0 (.three::early) .second rfl]
    have top : peak 0 (.three::early)=3 := threeBound early
    simp [heard,HeaderReader.reads,top,w3,pf,profile]
  · rw [views,show tape=_ from rfl,hearing true (.three::early) .second rfl]
    simp [heard,HeaderReader.reads,pt,profile,show val .three=3 from rfl]

theorem cTree (t q s : ℕ) : ∃ z : Tree, leavesOf z=cMasks t q s ∧
    actual false z=(true,List.replicate (q+s+3) 1) ∧ actual true z=(true,List.replicate (t+1) 1) := by
  let body := span .second (ones (q+1)) .one (paint (ones (s+1)) .second)
  obtain ⟨z,lz,zf,zt⟩ := W19HeardPivot.root (ones t) body
  have top : max (peak 0 (ones (q+1))) (val .one)=1 := by
    rw [ones,List.replicate_succ]
    change max (peak 1 (ones q)) 1=1
    rw [peakOnes 1 le_rfl];rfl
  have f : heard false 0 body=[1] := by
    rw [show body=_ from rfl,heardOff false .second rfl,top,onlySilent false 0 (ones (s+1)) .second rfl]
  have h : heard true 0 body=List.replicate (q+s+3) 1 := by
    rw [show body=_ from rfl,heardOn true .second rfl,onlyHeard true (ones (s+1)) .second rfl]
    have len : q+s+3=(q+1)+1+(s+1) := by omega
    simp [ones,val,len,List.replicate_add,List.append_assoc]
  refine ⟨W19LaneSwap.flipTree z,?_,?_,?_⟩
  · rw [W19LaneSwap.masks,lz]
    simp only [body,masks,(stamp (ones (s+1)) .second).2]
    simp [ones,cMasks,W19LaneSwap.swap,List.replicate_succ',List.append_assoc]
  · rw [W19LaneSwap.profile];simpa [h] using zt
  · rw [W19LaneSwap.profile];simpa [f,ones,List.replicate_succ',val] using zf
end W19FlatFiveOwners
