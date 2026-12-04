/- SPDX-License-Identifier: Apache-2.0 -/
import W19MixedACClosure

/-! At the first crossed pending frame one may still play the actual
AB-only A child, synchronizing both physical views. The terminal BC
restriction continues to refer to the same B residual. -/
namespace W19MixedFirstInversion
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19OutsideMiddle W19OutsidePivot W19CausalCursor
  W19MixedJointStart W19LimitStagePairs W19MixedACClosure W19OmegaRows W19ControlShape
noncomputable section

private theorem firstChild {H} (f : ℕ→ℕ) (hf : StrictMono f) (L R : Script (Value H)→ℕ→Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (al : ArchitectStep L) :
    ∀ d (k : Stack H d) (a b floor : ℕ),
      L ((sub d true).bind (render k false)) a → R ((sub d false).bind (render k true)) b →
      ∃ (z : Mark H) (n : ℕ),floor<z.value ∧
        (pending z.stack).flatten=List.replicate n .first ++ (pending k).flatten ∧
        L (.cut (z.view false)) z.value ∧ R (z.view true) z.value := by
  intro d
  induction d with
  | zero =>
    intro k a b floor hl hr
    obtain ⟨t,hi,p,q⟩ := leafStep k .first f hf L R bl br a b floor hl hr
    exact ⟨⟨k,t⟩,0,hi,rfl,p,q⟩
  | succ d ih =>
    intro k a b floor hl hr
    have win : L (.architect fun n=>(node (n+1) (sub d)).bind (render k false)) a := hl
    obtain ⟨n,hn⟩ := al _ _ win
    let tags := HeaderReader.first::List.replicate n .first
    have c0 : headerCount false tags=n+1 := by simp [tags,headerCount,HeaderReader.reads]
    have c1 : headerCount true tags=0 := by simp [tags,headerCount,HeaderReader.reads]
    obtain ⟨c,t,hi,p,q⟩ := openHeader k tags f hf L R bl br a b floor (c0.symm ▸ hn) (c1.symm ▸ hr)
    obtain ⟨s,o,hs,ht,l,r⟩ := enter c k f hf L R bl br t t t p q
    obtain ⟨z,m,gt,shape,pz,qz⟩ := ih s _ _ (o.getD t) l r
    have lower : t≤o.getD t := by cases o with
      | none => exact le_rfl
      | some v => exact (ht v rfl).le
    refine ⟨z,m+n,(hi.trans_le lower).trans gt,?_,pz,qz⟩
    rw [shape,hs]
    simp only [List.flatten_cons,List.replicate_add,List.append_assoc]

/-- Live A can cross its next AB-only cut despite an AC-visible mark later
in the physical stack. The entire suffix is retained. Each new unconsumed
mark before that suffix is AB-only, and AB's actual A rank drops. -/
theorem cross {H B C} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (k : B→Carrier) (l : C→Carrier) (x : Mark H)
    (tail : List HeaderReader) (front : (pending x.stack).flatten=.first::tail)
    (later : ∃ r∈tail,r.reads true=true)
    (y : Script B) (z : Script C) (a c floor : ℕ)
    (ab : PairTurn f (pay G j k) true (x.view false) y a)
    (ac : PairTurn f (rich G f j k l y) false (x.view true) z c) :
    ∃ (z' : Script C) (x' : Mark H) (n : ℕ),floor<x'.value ∧
      (pending x'.stack).flatten=List.replicate n .first ++ tail ∧
      W19BalancedDescent.rank (x'.view false)<W19BalancedDescent.rank (x.view false) ∧
      PairTurn f (pay G j k) false (x'.view false) y x'.value ∧
      PairTurn f (rich G f j k l y) true (x'.view true) z' x'.value := by
  let Q := rich G f j k l y
  have bad : ¬Q none := fun h=>h.1.1
  have must : Mandatory (x.view true) := by
    obtain ⟨r,mem,read⟩ := later
    exact pendingMandatory x true ⟨r,front ▸ List.mem_cons_of_mem _ mem,read⟩
  obtain ⟨z',t,win⟩ := returnC f Q bad (fun _ _ _ h=>h.1.2) _ must z c ac
  let L := fun s=>PairTurn f (pay G j k) true s y
  let R := fun s=>PairTurn f Q true s z'
  let T := W19BalancedDescent.Tracked (x.view false) L
  have bl : BuilderStep f L := leftTurnBuilder _ _ (fun h=>h.1) _
  have br : BuilderStep f R := leftTurnBuilder _ _ bad _
  have bt : BuilderStep f T := fun s b h=>(bl s b h.1).mono fun i hi=>⟨hi,h.2.builder (f i)⟩
  have at' : ArchitectStep T := by
    intro s b h
    obtain ⟨i,hi⟩ := h.1
    exact ⟨i,hi,h.2.architect i⟩
  obtain ⟨d,rest,found,eq⟩ := seekHead 0 _ .first _ front
  obtain ⟨s,aa,bb,more,hs,le,hL,hR⟩ := next x.stack x.value d .first rest found f hf T R
    bt br a t floor ⟨ab,.refl⟩ win
  obtain ⟨x',n,gt,shape,p,q⟩ := firstChild f hf T R bt br at' d s aa bb more hL hR
  exact ⟨z',x',n,le.trans_lt gt,by rw [shape,hs,eq],W19BalancedDescent.cut_lt p.2,p.1,q⟩

end
end W19MixedFirstInversion
