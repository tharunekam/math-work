/- SPDX-License-Identifier: Apache-2.0
Open one shared physical child with a mark in either, or both, incident
games. The unmarked view plays its entire original unmarked prefix and
does not switch turns at the selected leaf.
-/
import W19BalancedDescent
namespace W19ExclusiveOpening
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19NestedFirstCut
  W19LateCursorStack W19BalancedFrontier W19BalancedDescent

def result {A : Type} (flag : Bool) (p : Script A) := if flag then .cut p else p

private theorem headBalanced {fs : List (List HeaderReader)} {r : HeaderReader}
    {rest : List (List HeaderReader)} {d j : ℕ} (bal : Balanced fs)
    (h : seek d fs=some (j,r,rest)) : Balanced rest := by
  induction fs generalizing d with
  | nil => contradiction
  | cons word frames ih =>
    have up : Balanced frames := fun l hl => bal l (List.mem_cons_of_mem _ hl)
    obtain ⟨n,m,e⟩ := bal word List.mem_cons_self
    cases word with
    | nil => exact ih up h
    | cons t ts =>
      change some (d,t,ts::frames)=some (j,r,rest) at h
      obtain ⟨_,e'⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨_,rfl⟩ := Prod.mk.inj e'
      intro u hu
      rcases List.mem_cons.mp hu with eu|hm
      · subst u
        cases n with
        | zero =>
          cases m with
          | zero => contradiction
          | succ m =>
            change t::ts=List.replicate (m+1) .second at e
            rw [List.replicate_succ] at e
            exact ⟨0,m,(List.cons.inj e).2⟩
        | succ n =>
          cases m with
          | zero =>
            change t::ts=List.replicate (n+1) .first at e
            rw [List.replicate_succ] at e
            cases n with
            | zero => exact ⟨0,0,(List.cons.inj e).2⟩
            | succ n => exact ⟨n+1,0,(List.cons.inj e).2⟩
          | succ m => exact ⟨n,m,(List.cons.inj e).2⟩
      · exact up u hm

private theorem repBalanced (r : HeaderReader) (n : ℕ) {fs} (g : Balanced fs) :
    Balanced (List.replicate n r :: fs) := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  · cases r with
    | first =>
      cases n with
      | zero => exact ⟨0,0,rfl⟩
      | succ n => exact ⟨n+1,0,rfl⟩
    | second => exact ⟨0,n,rfl⟩
    | both =>
      refine ⟨n,n,?_⟩
      clear hw
      induction n with
      | zero => rfl
      | succ n ih => simpa only [List.replicate_succ,overlap] using congrArg (HeaderReader.both :: ·) ih
  · exact g w h

/-- First-only or second-only positive child, with both decorations
preserving their own previously accepted continuations. -/
theorem exclusive {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f) (r : HeaderReader) (one : r≠.both)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) :
    ∀ d (k : Stack H d), Balanced (pending k) → ∀ a b floor,
      L ((sub d (r.reads false)).bind (render k false)) a →
      R ((sub d (r.reads true)).bind (render k true)) b →
      ∃ (p : Port H), floor<p.value ∧
        L (result (r.reads false) (p.view false)) p.value ∧ R (result (r.reads true) (p.view true)) p.value := by
  intro d
  induction d with
  | zero =>
    intro k g a b floor lp rp
    obtain ⟨t,gt,p,q⟩ := leafStep k r f hf L R bl br a b floor lp rp
    exact ⟨⟨k,t,g⟩,gt,p,q⟩
  | succ d ih =>
    intro k g a b floor lp rp
    have choices : ∃ n,
        L ((node (headerCount false (List.replicate (n+1) r)) (sub d)).bind (render k false)) a ∧
        R ((node (headerCount true (List.replicate (n+1) r)) (sub d)).bind (render k true)) b := by
      cases r with
      | both => exact (one rfl).elim
      | first =>
        have hh : L (.architect (fun n => (node (n+1) (sub d)).bind (render k false))) a := lp
        obtain ⟨n,h⟩ := al _ _ hh
        have cl : headerCount false (List.replicate (n+1) .first)=n+1 := by simp [headerCount,HeaderReader.reads]
        have cr : headerCount true (List.replicate (n+1) .first)=0 := by simp [headerCount,HeaderReader.reads]
        exact ⟨n,cl.symm ▸ h,cr.symm ▸ rp⟩
      | second =>
        have hh : R (.architect (fun n => (node (n+1) (sub d)).bind (render k true))) b := rp
        obtain ⟨n,h⟩ := ar _ _ hh
        have cl : headerCount false (List.replicate (n+1) .second)=0 := by simp [headerCount,HeaderReader.reads]
        have cr : headerCount true (List.replicate (n+1) .second)=n+1 := by simp [headerCount,HeaderReader.reads]
        exact ⟨n,cl.symm ▸ lp,cr.symm ▸ h⟩
    obtain ⟨n,l,h⟩ := choices
    obtain ⟨c,total,lt,p,q⟩ := openHeader k _ f hf L R bl br a b floor l h
    have consume {ps : List HeaderReader} (v : W19CausalCursor.NodeCursor (Value d) (Value (d+1)) ps)
        (eq : ps=r::List.replicate n r)
        (hp : L (v.run false (sub d) (render k false)) total)
        (hq : R (v.run true (sub d) (render k true)) total) :
        ∃ out : Port H, floor<out.value ∧ L (result (r.reads false) (out.view false)) out.value ∧
          R (result (r.reads true) (out.view true)) out.value := by
      subst ps
      obtain ⟨v',o,roles,high,p',q'⟩ := enter v k f hf L R bl br total total total hp hq
      have g' : Balanced (pending v') := roles ▸ repBalanced r n g
      obtain ⟨out,gt,p'',q''⟩ := ih v' g' (o.getD total) (o.getD total) (o.getD total) p' q'
      have te : total ≤ o.getD total := by cases o with | none => exact le_rfl | some v => exact (high v rfl).le
      exact ⟨out,(lt.trans_le te).trans gt,p'',q''⟩
    exact consume c (List.replicate_succ ..) p q

theorem nextAny {H : ℕ} (x : Port H) (j : ℕ) (r : HeaderReader) (rest : List (List HeaderReader))
    (found : seek 0 (pending x.stack)=some (j,r,rest)) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor)
    (lp : L (x.view false) a) (rp : R (x.view true) b) :
    ∃ y : Port H, floor<y.value ∧ L (result (r.reads false) (y.view false)) y.value ∧
      R (result (r.reads true) (y.view true)) y.value := by
  obtain ⟨v,aa,bb,z,roles,ge,hl,hr⟩ := next x.stack x.value j r rest found f hf L R bl br a b floor lp rp
  have good : Balanced (pending v) := roles ▸ headBalanced x.balanced found
  by_cases e : r=.both
  · subst r
    obtain ⟨k,t,g,gt,p,q⟩ := openBalanced f hf L R bl br al ar j v good aa bb z hl hr
    exact ⟨⟨k,t,g⟩,ge.trans_lt gt,p,q⟩
  · obtain ⟨y,gt,p,q⟩ := exclusive f hf r e L R bl br al ar j v good aa bb z hl hr
    exact ⟨y,ge.trans_lt gt,p,q⟩
end W19ExclusiveOpening
