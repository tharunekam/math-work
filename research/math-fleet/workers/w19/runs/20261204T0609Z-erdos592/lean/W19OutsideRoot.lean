/- SPDX-License-Identifier: Apache-2.0
Synchronized opening of a physical root with a first-only phase and a
second-only phase. Zero quotas in the second projection are included.
-/
import W19OutsideAdvance
import W19ControlShape

namespace W19OutsideRoot
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19FinishTransfer W19OutsideAdvance W19ControlShape

theorem bindDone {A : Type} (p : Script A) : p.bind done=p := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

theorem rootTransfer (f : ℕ → ℕ) (d : ℕ) : Transfers f (root d) (root d) := by
  intro U h
  obtain ⟨n,hn⟩ := h
  have q : quant f (d+1) U := by
    cases n with
    | zero => exact (subForce f (d+1) false U).mp hn
    | succ n => exact (subForce f (d+1) true U).mp ⟨n,hn⟩
  intro m
  cases m with
  | zero => exact (subKeep f (d+1) false U).mpr q
  | succ m => exact ((subKeep f (d+1) true U).mpr q) m

/-- Choose genuinely shared physical indices for the two disclosed root
quotas, and execute the first first-only cut at any descendant depth. -/
theorem first {d : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value (d+1)) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (n m a b floor : ℕ)
    (hl : L (node (n+1) (sub d)) a) (hr : R (node m (sub d)) b) :
    ∃ p : Port (d+1), floor<p.value ∧ L (.cut (p.view false)) p.value ∧ R (p.view true) p.value := by
  let up : Stack (d+1) (d+1) := .root
  let tail := List.replicate n HeaderReader.first ++ List.replicate m .second
  let tags := HeaderReader.first :: tail
  have lcnt : headerCount false tags=n+1 := by simp [tags,tail,headerCount,HeaderReader.reads]
  have rcnt : headerCount true tags=m := by simp [tags,tail,headerCount,HeaderReader.reads]
  have eqL : L ((node (headerCount false tags) (sub d)).bind (render up false)) a := by
    change L ((node (headerCount false tags) (sub d)).bind done) a
    rw [lcnt]
    exact (congrArg (fun v : Script (Word (Value d)) => L v a) (bindDone (node (n+1) (sub d)))).mpr hl
  have eqR : R ((node (headerCount true tags) (sub d)).bind (render up true)) b := by
    change R ((node (headerCount true tags) (sub d)).bind done) b
    rw [rcnt]
    exact (congrArg (fun v : Script (Word (Value d)) => R v b) (bindDone (node m (sub d)))).mpr hr
  obtain ⟨c,t,hi,l,r⟩ := openHeader up tags f hf L R bl br a b floor eqL eqR
  obtain ⟨s,opt,hs,after,ls,rs⟩ := enter c up f hf L R bl br t t t l r
  have ph : Phase (pending s).flatten := by
    rw [hs]
    simpa only [up,pending,List.flatten_cons,List.flatten_nil,List.append_nil] using
      prependFirsts (Phase.seconds m) n
  obtain ⟨p,gt,lp,rp⟩ := firstChild f hf L R bl br al d s ph _ _ (opt.getD t) ls rs
  have bound : t≤opt.getD t := by cases opt with
    | none => exact le_rfl
    | some j => exact (after j rfl).le
  exact ⟨p,(hi.trans_le bound).trans gt,lp,rp⟩

end W19OutsideRoot
