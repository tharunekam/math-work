/- SPDX-License-Identifier: Apache-2.0
A physical leaf-row residual, interpreted in both real 591 scripts. Plain
Builder moves may be present before, between or after retained marks and
their number/continuation may depend on every previously chosen value.
-/
import W19ScriptHeader
namespace W19MarkedTape
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19PredictedHeader

inductive Tape (A : Type) : List HeaderReader → Type where
  | done (x : A) : Tape A []
  | plain {w : List HeaderReader} (next : ℕ → Tape A w) : Tape A w
  | mark (r : HeaderReader) {w : List HeaderReader} (next : ℕ → Tape A w) : Tape A (r::w)

def cutIf {A : Type} (b : Bool) (p : Script A) : Script A := if b then .cut p else p

def view {A : Type} {w : List HeaderReader} (t : Tape A w) (side : Bool) : Script A :=
  match t with
  | .done x => .done x
  | .plain next => .builder fun j => view (next j) side
  | .mark r next => .builder fun j => cutIf (r.reads side) (view (next j) side)

theorem terminal {A : Type} {w : List HeaderReader} (t : Tape A w) (h : w=[]) :
    view t false=view t true ∧ Plain (view t false) := by
  induction t with
  | done => exact ⟨rfl,trivial⟩
  | plain next ih =>
    exact ⟨congrArg Script.builder (funext fun j => (ih j h).1),fun j => (ih j h).2⟩
  | mark => contradiction

private theorem force_if {A : Type} (f : ℕ → ℕ) (P : A → Prop) (b : Bool) (p : Script A) :
    Force f P (cutIf b p) ↔ Force f P p := by cases b <;> rfl
private theorem keep_if {A : Type} (f : ℕ → ℕ) (P : A → Prop) (b : Bool) (p : Script A) :
    Keep f P (cutIf b p) ↔ Keep f P p := by cases b <;> rfl

theorem transfers {A : Type} {w : List HeaderReader} (t : Tape A w) (f : ℕ → ℕ) (b c : Bool) :
    Transfers f (view t b) (view t c) := by
  induction t with
  | done => exact fun _ h => h
  | plain next ih =>
    intro P hp
    change ∀ᶠ k in atTop, Force f P (view (next (f k)) b) at hp
    exact hp.mono fun k hk => ih (f k) P hk
  | mark r next ih =>
    intro P hp
    change ∀ᶠ k in atTop, Force f P (cutIf (r.reads b) (view (next (f k)) b)) at hp
    exact hp.mono fun k hk => (keep_if ..).mpr (ih (f k) P ((force_if ..).mp hk))

private theorem fresh {A : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script A → ℕ → Prop) (ls : BuilderStep f L) (rs : BuilderStep f R)
    (x y : ℕ → Script A) (a b floor : ℕ) (hl : L (.builder x) a) (hr : R (.builder y) b) :
    ∃ n, floor<n ∧ L (x n) n ∧ R (y n) n := by
  have h : ∀ᶠ i in atTop, floor<f i := (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
  obtain ⟨i,hi,hx,hy⟩ := (h.and ((ls x a hl).and (rs y b hr))).exists
  exact ⟨f i,hi,hx,hy⟩

/-- Consume every physical plain Builder before the next retained cell
and then that cell on both incident views. The common value is chosen
from genuinely eventual responses, not declared beforehand. -/
theorem peel {A : Type} {w : List HeaderReader} (t : Tape A w) (r : HeaderReader)
    (rest : List HeaderReader) (hw : w=r::rest) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script A → ℕ → Prop) (ls : BuilderStep f L) (rs : BuilderStep f R)
    (a b floor : ℕ) (hl : L (view t false) a) (hr : R (view t true) b) :
    ∃ (t' : Tape A rest) (last : ℕ), floor < last ∧
      L (cutIf (r.reads false) (view t' false)) last ∧
      R (cutIf (r.reads true) (view t' true)) last := by
  induction t generalizing r rest a b floor with
  | done => contradiction
  | plain next ih =>
    obtain ⟨n,hn,hx,hy⟩ := fresh f hf L R ls rs _ _ a b floor hl hr
    obtain ⟨t',last,hi,ha,hb⟩ := ih n r rest hw n n n hx hy
    exact ⟨t',last,hn.trans hi,ha,hb⟩
  | mark i next _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj hw
    obtain ⟨n,hn,hx,hy⟩ := fresh f hf L R ls rs _ _ a b floor hl hr
    exact ⟨next n,n,hn,hx,hy⟩

end W19MarkedTape
