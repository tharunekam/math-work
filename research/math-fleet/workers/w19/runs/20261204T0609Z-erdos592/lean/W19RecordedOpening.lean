/- SPDX-License-Identifier: Apache-2.0
A genuinely causal opening: elect the two currently live Architect
witnesses first. Only then may a plan be selected. Unmarked views have
zero quota and append no artificial Architect digit.
-/
import W19LocalChoice
import W19LateCursorStack
namespace W19RecordedOpening
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19CausalCursor W19LateCursorStack W19LocalChoice W19ControlShape

inductive Exposed (right : Bool) (K : ℕ) (other past : List ℕ) :
    Bool → ℕ → List ℕ → Prop where
  | inactive : Exposed right K other past false 0 past
  | positive (n : ℕ) (pos : Possible right K (past++[n]) other) :
      Exposed right K other past true (n+1) (past++[n])

theorem elect {H d : ℕ} {f : ℕ→ℕ} {right K other} (o : Observer (Value H) f right K other)
    (past : List ℕ) (tag : Bool) (up : Stack H (d+1)) (side : Bool) (a : ℕ)
    (win : o.win past ((sub (d+1) tag).bind (render up side)) a) :
    ∃ n hs, Exposed right K other past tag n hs ∧
      o.win hs ((node n (sub d)).bind (render up side)) a := by
  cases tag with
  | false => exact ⟨0,past,.inactive,win⟩
  | true =>
    obtain ⟨n,hn,hp⟩ := o.ask past (fun n => (node (n+1) (sub d)).bind (render up side)) a win
    exact ⟨n+1,past++[n],.positive n hp,hn⟩

/-- The two newly visible quotas are arbitrary legitimate live digits.
The layout selector sees exactly them and the past, then commits one full
physical header before any leaf of this node is visited. -/
theorem child {H d : ℕ} {f : ℕ→ℕ} (hf : StrictMono f) {lb lk lh rb rk rh}
    (L : Observer (Value H) f lb lk lh) (R : Observer (Value H) f rb rk rh)
    (lp rp : List ℕ) (up : Stack H (d+1)) (tag : HeaderReader) (a b : ℕ)
    (sl : L.win lp ((sub (d+1) (tag.reads false)).bind (render up false)) a)
    (sr : R.win rp ((sub (d+1) (tag.reads true)).bind (render up true)) b) :
    ∃ n m ls rs, Exposed lb lk lh lp (tag.reads false) n ls ∧
      Exposed rb rk rh rp (tag.reads true) m rs ∧
      ∀ plan, headerCount false plan=n → headerCount true plan=m → ∀ floor,
        ∃ (c : NodeCursor (Value d) (Value (d+1)) plan) (total : ℕ), floor<total ∧
          L.win ls (c.run false (sub d) (render up false)) total ∧
          R.win rs (c.run true (sub d) (render up true)) total := by
  obtain ⟨n,ls,hn,wl⟩ := elect L lp (tag.reads false) up false a sl
  obtain ⟨m,rs,hm,wr⟩ := elect R rp (tag.reads true) up true b sr
  refine ⟨n,m,ls,rs,hn,hm,?_⟩
  intro plan hl hr floor
  subst n m
  exact openHeader up plan f hf (L.win ls) (R.win rs) (L.build ls) (R.build rs) a b floor wl wr

/-- A root has no +1 re-encoding. The numeral in the history is exactly
the cardinality of its purchased root index list. -/
theorem rootOpen {d : ℕ} {f : ℕ→ℕ} (hf : StrictMono f) {lb lk lh rb rk rh}
    (L : Observer (Value (d+1)) f lb lk lh) (R : Observer (Value (d+1)) f rb rk rh)
    (a b : ℕ) (sl : L.win [] (root d) a) (sr : R.win [] (root d) b) :
    ∃ n m, Possible lb lk [n] lh ∧ Possible rb rk [m] rh ∧
      ∀ plan, headerCount false plan=n → headerCount true plan=m → ∀ floor,
        ∃ (c : NodeCursor (Value d) (Value (d+1)) plan) (total : ℕ), floor<total ∧
          L.win [n] (c.run false (sub d) Script.done) total ∧
          R.win [m] (c.run true (sub d) Script.done) total := by
  obtain ⟨n,wn,hn⟩ := L.ask [] (fun n => node n (sub d)) a sl
  obtain ⟨m,wm,hm⟩ := R.ask [] (fun m => node m (sub d)) b sr
  refine ⟨n,m,hn,hm,?_⟩
  intro plan hl hr floor
  subst n m
  have ident {A : Type} (t : Script A) : t.bind Script.done=t := by
    induction t with
    | done => rfl
    | builder t ih => exact congrArg Script.builder (funext ih)
    | architect t ih => exact congrArg Script.architect (funext ih)
    | cut _ ih => exact congrArg Script.cut ih
  apply openHeader (.root : Stack (d+1) (d+1)) plan f hf (L.win _) (R.win _) (L.build _) (R.build _)
    a b floor
  · exact (congrArg (fun t => L.win [headerCount false plan] t a)
      (ident (node (headerCount false plan) (sub d)))).mpr wn
  · exact (congrArg (fun t => R.win [headerCount true plan] t b)
      (ident (node (headerCount true plan) (sub d)))).mpr wm

end W19RecordedOpening
