/- SPDX-License-Identifier: Apache-2.0
Duplicating one live pair before its opponent first moves permits an
entirely common header at every entered level. The exact saved typed
stack then identifies the next marked child in both future views, even
when the two new opponent constraints no longer agree.
-/
import W19NoPlainFirstCut
import W19StackSeam
namespace W19DiagonalOpening
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19PredictedHeader
  W19CausalCursor W19NestedFirstCut W19LateCursorStack W19ControlShape W19PlainWingFanning W19MarkedCuts

def AllBoth (frames : List (List HeaderReader)) : Prop := ∀ w ∈ frames, ∀ r ∈ w, r = .both

private theorem sameIndices (xs : List (HeaderReader × ℕ)) (h : ∀ z∈xs,z.1=.both) :
    headerIndices false xs=headerIndices true xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨r,n⟩ := p
    have e : r=.both := h _ List.mem_cons_self
    subst r
    simpa [headerIndices,HeaderReader.reads] using ih (fun z hz => h _ (List.mem_cons_of_mem _ hz))

theorem equalViews {H d : ℕ} (k : Stack H d) (all : AllBoth (pending k)) :
    ∀ x, render k false x = render k true x := by
  induction k with
  | root => exact fun _ => rfl
  | @frame d rs c up ih =>
    have hi : headerIndices false c.marks = headerIndices true c.marks := by
      apply sameIndices
      intro z hz
      exact all rs List.mem_cons_self z.1 (c.roles ▸ List.mem_map_of_mem hz)
    have hu := ih (fun w hw => all w (List.mem_cons_of_mem _ hw))
    intro x
    simp only [render,NodeCursor.run,childRun,hi]
    exact congrArg (Script.bind _) (funext fun ys => hu _)

theorem seek_none {d : ℕ} {frames : List (List HeaderReader)} (h : seek d frames=none) :
    ∀ w∈frames,w=[] := by
  induction frames generalizing d with
  | nil => simp
  | cons w fs ih =>
    cases w with
    | nil =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · rfl
      · exact ih h _ hm
    | cons r rs => contradiction

theorem seek_both {d j : ℕ} {r : HeaderReader} {fs rest : List (List HeaderReader)}
    (all : AllBoth fs) (h : seek d fs=some (j,r,rest)) : r=.both := by
  induction fs generalizing d with
  | nil => contradiction
  | cons w fs ih =>
    cases w with
    | nil => exact ih (fun w hw => all w (List.mem_cons_of_mem _ hw)) h
    | cons t ts =>
      change some (d,t,ts::fs)=some (j,r,rest) at h
      obtain ⟨_,ht⟩ := Prod.mk.inj (Option.some.inj h)
      rw [← (Prod.mk.inj ht).1]
      exact all _ List.mem_cons_self _ List.mem_cons_self

private theorem keepBoth (n : ℕ) {fs} (h : AllBoth fs) :
    AllBoth (List.replicate n HeaderReader.both :: fs) := by
  intro w hw r hr
  rcases List.mem_cons.mp hw with rfl|hm
  · exact (List.mem_replicate.mp hr).2
  · exact h _ hm _ hr

/-- The diagonal first cut keeps the whole actual post-leaf stack.
There is no claim of a free choice of the raw positive digits: each
one is obtained from the single currently live source, then reused
in its duplicate before either opponent has a move. -/
theorem openDiagonal {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script (Value H) → ℕ → Prop) (bs : BuilderStep f L) (ar : ArchitectStep L) :
    ∀ d (k : Stack H d), AllBoth (pending k) → ∀ a floor : ℕ,
      L ((sub d true).bind (render k false)) a →
      ∃ (out : Stack H 0) (t : ℕ), AllBoth (pending out) ∧ floor<t ∧ L (.cut (render out false t)) t := by
  intro d
  induction d with
  | zero =>
    intro k all a floor hl
    change L (.builder (fun t => .cut (render k false t))) a at hl
    have fresh : ∀ᶠ i in atTop, floor<f i := (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
    obtain ⟨i,lt,h⟩ := (fresh.and (bs _ a hl)).exists
    exact ⟨k,f i,all,lt,h⟩
  | succ d ih =>
    intro k all a floor hl
    obtain ⟨n,hn⟩ := ar _ _ hl
    let path := List.replicate (n+1) HeaderReader.both
    have count (b : Bool) : headerCount b path = n+1 := by simp [headerCount,path,HeaderReader.reads]
    have l : L ((node (headerCount false path) (sub d)).bind (render k false)) a := by rw [count]; exact hn
    have r : L ((node (headerCount true path) (sub d)).bind (render k true)) a := by rw [count,← funext (equalViews k all)]; exact hn
    obtain ⟨c,total,lt,hp,hq⟩ := openHeader k path f hf L L bs bs a a floor l r
    have visit {ps : List HeaderReader} (t : NodeCursor (Value d) (Value (d+1)) ps)
        (e : ps = .both :: List.replicate n .both)
        (lv : L (t.run false (sub d) (render k false)) total)
        (rv : L (t.run true (sub d) (render k true)) total) :
        ∃ (out : Stack H 0) (t : ℕ), AllBoth (pending out) ∧ floor<t ∧ L (.cut (render out false t)) t := by
      subst ps
      obtain ⟨q,o,past,hi,hj,_⟩ := enter t k f hf L L bs bs total total total lv rv
      have anew : AllBoth (pending q) := past ▸ keepBoth n all
      obtain ⟨out,v,good,high,win⟩ := ih q anew (o.getD total) (o.getD total) hj
      have te : total ≤ o.getD total := by cases o with | none => exact le_rfl | some t => exact (hi t rfl).le
      exact ⟨out,v,good,(lt.trans_le te).trans high,win⟩
    exact visit c (List.replicate_succ ..) hp hq

private theorem assoc {A B C : Type} (p : Script A) (k : A → Script B) (j : B → Script C) :
    (p.bind k).bind j = p.bind (fun x => (k x).bind j) := by
  induction p with
  | done => rfl
  | cut p ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

/-- After the first cut the two new pair views can have unrelated
winning continuations. When the saved diagonal stack has a pending
mark, its next child is common and can be opened online by both. -/
theorem reopen {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f) (k : Stack H 0) (x : ℕ)
    (all : AllBoth (pending k)) (pendingMark : seek 0 (pending k) ≠ none)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (render k false x) a) (hr : R (render k true x) b) :
    ∃ (u v : Script (Value H)) (last : ℕ), floor<last ∧ Transfers f u v ∧
      L (.cut u) last ∧ R (.cut v) last := by
  cases h : seek 0 (pending k) with
  | none => exact (pendingMark h).elim
  | some mark =>
    obtain ⟨j,r,rest⟩ := mark
    obtain rfl := seek_both all h
    obtain ⟨t,aa,bb,lst,_,ge,p,q⟩ := next k x j .both rest h f hf L R bl br a b floor hl hr
    obtain ⟨inner,z,gt,tr,l,r⟩ := firstJointCut f hf L R bl br al ar j (render t false) (render t true)
      aa bb lst p q
    exact ⟨_,_,z,ge.trans_lt gt,bindTransfer (tr false true) (transfer t f false true),l,r⟩
end W19DiagonalOpening
