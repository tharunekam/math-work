/- SPDX-License-Identifier: Apache-2.0
Process an AC-only chronological prefix of the actual A stack while
leaving B entirely frozen. A fresh second-only leaf decreases the AC
script rank; no upper bound on nested child quotas is used. Cursor
descent is dual to the W19 outside first-only operation built on the
accepted Erdős 591 methods of @aliuyar1234,
618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19MixedInsideBCPromise
namespace W19MixedACPhase
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19OutsideMiddle W19OutsidePivot W19CausalCursor
  W19MixedJointStart
noncomputable section

def Phase (w : List HeaderReader) := ∃ n m,w=List.replicate n .second ++ List.replicate m .first

theorem prepend {w} (ph : Phase w) (n : ℕ) : Phase (List.replicate n .second ++ w) := by
  obtain ⟨a,b,rfl⟩ := ph
  exact ⟨n+a,b,by rw [List.replicate_add,List.append_assoc]⟩

/-- Physical descent throughout one selected AC-only child. -/
theorem child {H} (f : ℕ→ℕ) (hf : StrictMono f) (L R : Script (Value H)→ℕ→Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (ar : ArchitectStep R) :
    ∀ d (k : Stack H d),Phase (pending k).flatten → ∀ a b floor,
      L ((sub d false).bind (render k false)) a → R ((sub d true).bind (render k true)) b →
      ∃ z : Mark H,floor<z.value ∧ Phase (pending z.stack).flatten ∧
        L (z.view false) z.value ∧ R (.cut (z.view true)) z.value := by
  intro d
  induction d with
  | zero =>
    intro k ph a b floor hl hr
    obtain ⟨t,hi,p,q⟩ := leafStep k .second f hf L R bl br a b floor hl hr
    exact ⟨⟨k,t⟩,hi,ph,p,q⟩
  | succ d ih =>
    intro k ph a b floor hl hr
    have win : R (.architect fun n=>(node (n+1) (sub d)).bind (render k true)) b := hr
    obtain ⟨n,hn⟩ := ar _ _ win
    let plan := HeaderReader.second::List.replicate n .second
    have c0 : headerCount false plan=0 := by simp [plan,headerCount,HeaderReader.reads]
    have c1 : headerCount true plan=n+1 := by simp [plan,headerCount,HeaderReader.reads]
    obtain ⟨c,t,hi,p,q⟩ := openHeader k plan f hf L R bl br a b floor (c0.symm ▸ hl) (c1.symm ▸ hn)
    obtain ⟨s,o,eq,lt,l,r⟩ := enter c k f hf L R bl br t t t p q
    have ph' : Phase (pending s).flatten := eq ▸ prepend ph n
    obtain ⟨z,hz,zp,lr,rr⟩ := ih s ph' _ _ (o.getD t) l r
    have low : t≤o.getD t := by cases o with
      | none => exact le_rfl
      | some v => exact (lt v rfl).le
    exact ⟨z,(hi.trans_le low).trans hz,zp,lr,rr⟩

/-- Every remaining AC mark comes before every AB mark. Either the
AC script is now physically plain, or its actual first residual is
mandatory and can advance whenever the live AC opponent returns. -/
theorem advance {H} (p : Mark H) (ph : Phase (pending p.stack).flatten) :
    Plain (p.view true) ∨ Mandatory (p.view true) ∧
    ∀ (f : ℕ→ℕ), StrictMono f → ∀ (L R : Script (Value H)→ℕ→Prop),
      BuilderStep f L → BuilderStep f R → ArchitectStep R → ∀ a b floor,
      L (p.view false) a → R (p.view true) b →
      ∃ q : Mark H,floor<q.value ∧ Phase (pending q.stack).flatten ∧
        W19BalancedDescent.rank (q.view true)<W19BalancedDescent.rank (p.view true) ∧
        L (q.view false) q.value ∧ R (.cut (q.view true)) q.value := by
  obtain ⟨n,m,h⟩ := ph
  cases n with
  | zero =>
    left
    apply plain_of_silent
    intro rs hm r hr
    have mem := List.mem_flatten.mpr ⟨rs,hm,hr⟩
    rw [h] at mem
    have eq : r=HeaderReader.first := (List.mem_replicate.mp mem).2
    rw [eq]
    rfl
  | succ n =>
    right
    have eq : (pending p.stack).flatten=.second::(List.replicate n .second ++ List.replicate m .first) := by
      simpa only [List.replicate_succ,List.cons_append] using h
    refine ⟨?_,?_⟩
    · intro s x read sorted
      exact pendingMandatory p true ⟨.second,by simp [eq],rfl⟩ read sorted
    · intro f hf L R bl br ar a b floor hl hr
      let T := W19BalancedDescent.Tracked (p.view true) R
      have bt : BuilderStep f T := fun t b h=>(br t b h.1).mono fun i hi=>⟨hi,h.2.builder (f i)⟩
      have at' : ArchitectStep T := by
        intro t b h
        obtain ⟨i,hi⟩ := ar t b h.1
        exact ⟨i,hi,h.2.architect i⟩
      obtain ⟨j,rest,hit,he⟩ := seekHead 0 _ .second _ eq
      obtain ⟨s,ac,bc,floor',hs,le,l,r⟩ := next p.stack p.value j .second rest hit f hf L T bl bt
        a b floor hl ⟨hr,.refl⟩
      have phase : Phase (pending s).flatten := ⟨n,m,by rw [hs,he]⟩
      obtain ⟨z,hi,zp,p',q'⟩ := child f hf L T bl bt at' j s phase ac bc floor' l r
      exact ⟨z,le.trans_lt hi,zp,W19BalancedDescent.cut_lt q'.2,p',q'.1⟩

end
end W19MixedACPhase
