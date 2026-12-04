/- SPDX-License-Identifier: Apache-2.0
A physical step reads its true next pending child (one reader or both).
All current wins survive, and the pair of script ranks strictly decreases
even when one reader goes on without switching.
-/
import W19ExclusiveOpening
import Mathlib.Data.Prod.Lex
namespace W19ExclusiveDescent
open Filter W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19NestedFirstCut
  W19LateCursorStack W19BalancedDescent W19ExclusiveOpening

abbrev RankPair := Ordinal.{0} ×ₗ Ordinal.{0}
noncomputable def measure {H} (p : Port H) : RankPair := toLex (rank (p.view false),rank (p.view true))

def PartialHandoff {H} (p q : Port H) (r : HeaderReader) : Prop :=
  (∃ j rest,seek 0 (pending p.stack)=some (j,r,rest)) ∧
  ∀ b,Prefix (p.view b) (result (r.reads b) (q.view b))

theorem decreases {H} {p q : Port H} {r} (h : PartialHandoff p q r) : measure q < measure p := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  cases r with
  | first => exact Or.inl (cut_lt (h.2 false))
  | both => exact Or.inl (cut_lt (h.2 false))
  | second =>
    have l := rank_le (h.2 false)
    change rank (q.view false) ≤ rank (p.view false) at l
    rcases lt_or_eq_of_le l with lt|eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,cut_lt (h.2 true)⟩

private theorem builderTrack {A} (f : ℕ → ℕ) (s : Script A) (L : Script A → ℕ → Prop)
    (bl : BuilderStep f L) : BuilderStep f (Tracked s L) := by
  intro t a h
  exact (bl t a h.1).mono fun i hi => ⟨hi,h.2.builder (f i)⟩

private theorem architectTrack {A} (s : Script A) (L : Script A → ℕ → Prop)
    (al : ArchitectStep L) : ArchitectStep (Tracked s L) := by
  intro t a h
  obtain ⟨n,hn⟩ := al t a h.1
  exact ⟨n,hn,h.2.architect n⟩

theorem advanceOrDone {H} (x : Port H) (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (x.view false) a) (hr : R (x.view true) b) :
    (x.view false=x.view true ∧ Plain (x.view false)) ∨
    ∃ (r : HeaderReader) (y : Port H), floor<y.value ∧ PartialHandoff x y r ∧
      L (result (r.reads false) (y.view false)) y.value ∧ R (result (r.reads true) (y.view true)) y.value := by
  cases h : seek 0 (pending x.stack) with
  | none => exact Or.inl (W19StackSeam.exhausted x.stack (W19DiagonalOpening.seek_none h) x.value)
  | some mark =>
    obtain ⟨j,r,rs⟩ := mark
    obtain ⟨y,high,p,q⟩ := nextAny x j r rs h f hf _ _
      (builderTrack f _ L bl) (builderTrack f _ R br) (architectTrack _ L al)
      (architectTrack _ R ar) a b floor ⟨hl,.refl⟩ ⟨hr,.refl⟩
    exact Or.inr ⟨r,y,high,⟨⟨j,rs,h⟩,(fun i => by cases i; exact p.2; exact q.2)⟩,p.1,q.1⟩
end W19ExclusiveDescent
