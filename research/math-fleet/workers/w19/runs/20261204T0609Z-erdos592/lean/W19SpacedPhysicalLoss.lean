/- SPDX-License-Identifier: Apache-2.0
The finish, weaving and increasing-play proofs below are adapted from
@aliuyar1234's accepted Erdős 591 proof, upstream 618a8ba165fb9d0097808c5bf546444d1790f289,
lines 2285–2330. The final loss theorem applies to arbitrary script values,
including physical height three, and to any starting floor.
-/
import W19SparseBuilderLoss
namespace W19SpacedPhysicalLoss
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer
  W19MarkedCuts W19WeaveTokens W19SparseBuilderLoss

private theorem followsFinish {A B : Type} {p : Script A} {s x} (h : Reads p s x)
    (k : A → B) (bad : B) (hn : Event.cut ∉ s) : Follows (p.finish k bad) s (k x) := by
  induction h with
  | done => exact .done _
  | architect h ih => exact .architect (ih (fun hm => hn (List.mem_cons_of_mem _ hm)))
  | builder h ih => exact .builder (ih (fun hm => hn (List.mem_cons_of_mem _ hm)))
  | cut => exact (hn List.mem_cons_self).elim

private def turn {A B : Type} (first : Bool) (p : Script A) (q : Script B) :=
  if first then p.interleave q else
    q.untilCut (fun y => p.finish (fun x => some (x,y,true)) none)
      (fun next => p.interleave next)

private theorem followsWeave {A B : Type} {first b : Bool} {s t u : List Event}
    (hw : Weave first s t u b) {p : Script A} {q : Script B} {x y}
    (hp : Reads p s x) (hq : Reads q t y) :
    Follows (turn first p q) u (some (x,y,b)) := by
  induction hw generalizing p q with
  | finishLeft hn => cases hp; exact followsFinish hq _ _ hn
  | finishRight hn => cases hq; exact followsFinish hp _ _ hn
  | leftMove he _ ih =>
    cases hp with
    | architect ht => exact .architect (ih ht hq)
    | builder ht => exact .builder (ih ht hq)
    | cut => exact (he rfl).elim
  | rightMove he _ ih =>
    cases hq with
    | architect ht => exact .architect (ih hp ht)
    | builder ht => exact .builder (ih hp ht)
    | cut => exact (he rfl).elim
  | leftCut _ ih => cases hp with | cut ht => exact ih ht hq
  | rightCut _ ih => cases hq with | cut ht => exact ih hp ht

private theorem followsIncreasing {A : Type} {p : LabelledGame (Option A)} {s a}
    (h : Follows p s a) (last : ℕ) (hs : (last :: s.filterMap Event.number).Pairwise (· < ·)) :
    Follows (increasing p last) s a := by
  induction h generalizing last with
  | done => exact .done _
  | architect ht ih => exact .architect (ih last hs)
  | @builder t n s a ht ih =>
    have hp : (last :: n :: s.filterMap Event.number).Pairwise (· < ·) := hs
    have hl := (List.pairwise_cons.mp hp).1 n List.mem_cons_self
    apply Follows.builder
    simpa [increasing,hl] using ih n (List.pairwise_cons.mp hp).2

theorem playback {A B : Type} {p : Script A} {q : Script B} {l r s x y side}
    (left : Reads p l x) (right : Reads q r y) (woven : Weave true l r s side)
    (floor : ℕ) (sorted : (floor::s.filterMap Event.number).Pairwise (·<·)) :
    Follows (increasing (p.interleave q) floor) s (some (x,y,side)) :=
  followsIncreasing (followsWeave woven left right) floor sorted

theorem nonedges {A B : Type} (p : Script A) (q : Script B)
    (P : Option (A×B×Bool)→Prop) (f : ℕ→ℕ) (floor : ℕ)
    (lose : ((increasing (p.interleave q) floor).score P).outcome f false) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ l r s x y side,
      Reads p l x → Reads q r y → Weave true l r s side →
      (floor::s.filterMap Event.number).Pairwise (·<·) → Spaced (f∘h) [] s → ¬P (some (x,y,side)) := by
  obtain ⟨h,hh,avoid⟩ := W19SparseBuilderLoss.avoid _ P f lose
  exact ⟨h,hh,fun _ _ _ _ _ _ left right woven sorted sp =>
    avoid _ _ (playback left right woven floor sorted) sp⟩
end W19SpacedPhysicalLoss
