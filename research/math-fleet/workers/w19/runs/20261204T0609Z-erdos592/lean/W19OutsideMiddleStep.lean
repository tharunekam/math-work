/- SPDX-License-Identifier: Apache-2.0
Advance a live middle owner through one actual marked leaf. The two
positive child quotas are independent and the unique joint leaf may
be hidden below an arbitrary number of first-only subtrees.
-/
import W19OutsideMiddle

namespace W19OutsideMiddleStep
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19LateCursorStack W19NestedFirstCut W19OutsidePivot W19OutsideMiddle
  W19BalancedDescent W19CausalCursor

private theorem above (t : ℕ) (o : Option ℕ) (ho : ∀ j∈o,t<j) : t≤o.getD t := by
  cases o with
  | none => exact le_rfl
  | some j => exact (ho j rfl).le

/-- A jointly-marked child with only second-reader siblings left outside
it yields either the next exclusive first leaf or the unique joint leaf.
Future counts are read exclusively from the current genuine live scripts. -/
theorem descendJoint {H} (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R) :
    ∀ d (s : Stack H d), After (pending s).flatten → ∀ a b floor,
      L ((sub d true).bind (render s false)) a → R ((sub d true).bind (render s true)) b →
      Hit L R floor := by
  intro d
  induction d with
  | zero =>
    intro s phase a b floor hl hr
    obtain ⟨t,gt,l,r⟩ := leafStep s .both f hf L R bl br a b floor hl hr
    exact ⟨⟨s,t⟩,true,gt,phase,l,r⟩
  | succ d ih =>
    intro s phase a b floor hl hr
    have lc : L (.architect fun n => (node (n+1) (sub d)).bind (render s false)) a := hl
    have rc : R (.architect fun m => (node (m+1) (sub d)).bind (render s true)) b := hr
    obtain ⟨n,hn⟩ := al _ _ lc
    obtain ⟨m,hm⟩ := ar _ _ rc
    cases n with
    | zero =>
      let tags := HeaderReader.both :: List.replicate m .second
      have aeq : headerCount false tags=1 := by simp [tags,headerCount,HeaderReader.reads]
      have beq : headerCount true tags=m+1 := by simp [tags,headerCount,HeaderReader.reads]
      obtain ⟨cc,t,gt,l,r⟩ := openHeader s tags f hf L R bl br a b floor (aeq.symm ▸ hn) (beq.symm ▸ hm)
      obtain ⟨s',o,e,ho,ll,rr⟩ := enter cc s f hf L R bl br t t t l r
      have phase' : After (pending s').flatten := e ▸ secondPrefix phase m
      obtain ⟨p,j,hi,form,lp,rp⟩ := ih s' phase' _ _ (o.getD t) ll rr
      exact ⟨p,j,(gt.trans_le (above _ _ ho)).trans hi,form,lp,rp⟩
    | succ n =>
      have ce : plan (n+1) m=.first::plan n m := by simp only [plan,List.replicate_succ,List.cons_append]
      have aeq : headerCount false (.first::plan n m)=n+1+1 := ce ▸ (counts (n+1) m).1
      have beq : headerCount true (.first::plan n m)=m+1 := ce ▸ (counts (n+1) m).2
      obtain ⟨c,t,gt,l,r⟩ := openHeader s (.first::plan n m) f hf L R bl br a b floor
        (aeq.symm ▸ hn) (beq.symm ▸ hm)
      obtain ⟨s',o,e,ho,ll,rr⟩ := enter c s f hf L R bl br t t t l r
      have phase' : Before (pending s').flatten := e ▸ pivotPrefix phase n m
      obtain ⟨p,j,hi,form,lp,rp⟩ := descendFirst f hf L R bl br al d s' phase' _ _ (o.getD t) ll rr
      exact ⟨p,j,(gt.trans_le (above _ _ ho)).trans hi,form,lp,rp⟩

/-- One whole step from a reachable pre-pivot cut. The first-view rank
strictly decreases even when the new joint pivot is still nested below
a newly chosen positive quota. -/
theorem advance {H} (p : Mark H) (phase : Before (pending p.stack).flatten)
    (f : ℕ → ℕ) (hf : StrictMono f) (L R : Script (Value H) → ℕ → Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R)
    (a b floor : ℕ) (hl : L (p.view false) a) (hr : R (p.view true) b) :
    ∃ (q : Mark H) (joint : Bool), floor<q.value ∧ rank (q.view false)<rank (p.view false) ∧
      (if joint then After else Before) (pending q.stack).flatten ∧
      L (.cut (q.view false)) q.value ∧ R (if joint then .cut (q.view true) else q.view true) q.value := by
  let T := Tracked (p.view false) L
  have bt : BuilderStep f T := fun t a h => (bl t a h.1).mono fun i hi => ⟨hi,h.2.builder (f i)⟩
  have at' : ArchitectStep T := by
    intro t a h
    obtain ⟨i,hi⟩ := al t a h.1
    exact ⟨i,hi,h.2.architect i⟩
  have hit : Hit T R floor := by
    obtain ⟨n,m,he⟩ := phase
    cases n with
    | zero =>
      obtain ⟨j,rest,found,hh⟩ := seekHead 0 _ .both (List.replicate m .second) he
      obtain ⟨s,aa,bb,z,hs,le,l,r⟩ := next p.stack p.value j .both rest found f hf T R
        bt br a b floor ⟨hl,.refl⟩ hr
      have post : After (pending s).flatten := ⟨m,hs ▸ hh⟩
      obtain ⟨q,j,gt,form,lp,rp⟩ := descendJoint f hf T R bt br at' ar _ s post aa bb z l r
      exact ⟨q,j,le.trans_lt gt,form,lp,rp⟩
    | succ n =>
      have eq : (pending p.stack).flatten=.first::plan n m := by
        simpa only [plan,List.replicate_succ,List.cons_append] using he
      obtain ⟨j,rest,found,hh⟩ := seekHead 0 _ .first (plan n m) eq
      obtain ⟨s,aa,bb,z,hs,le,l,r⟩ := next p.stack p.value j .first rest found f hf T R
        bt br a b floor ⟨hl,.refl⟩ hr
      have pre : Before (pending s).flatten := ⟨n,m,hs ▸ hh⟩
      obtain ⟨q,j,gt,form,lp,rp⟩ := descendFirst f hf T R bt br at' _ s pre aa bb z l r
      exact ⟨q,j,le.trans_lt gt,form,lp,rp⟩
  obtain ⟨q,j,gt,phase',lp,rp⟩ := hit
  exact ⟨q,j,gt,cut_lt lp.2,phase',lp.1,rp⟩

end W19OutsideMiddleStep
