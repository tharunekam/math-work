/- SPDX-License-Identifier: Apache-2.0
Apply the outcome realization of the actual root game within an arbitrary
infinite builder set. For a triangle-free graph the positive branch has
three-level inside traces with the established large-cut bounds.
-/
import W19UnmarkedInsideObstruction
import Mathlib.Data.Nat.Nth

namespace W19ReducedRootDichotomy
open Filter W19GamePrediction W19PlainFinish W19CursorTransfer W19ControlShape W19OutsideGraph
  W19UnmarkedInsideObstruction W19FamilyReduction W19InsideFiveCuts W19ActualTraceCover W19LateBranchRules W19GlobalTurns

theorem reindex {L : Type} (t : LabelledGame L) (p : L → Prop) (h f : ℕ → ℕ) (b : Bool) :
    ((t.reindex h).score p).outcome f b ↔ (t.score p).outcome (h∘f) b := by
  induction t with
  | terminal => rfl
  | architect t ih => cases b <;> simp only [LabelledGame.reindex,LabelledGame.score,PairGame.outcome] <;>
      simp_rw [ih]
  | builder t ih =>
    change (∀ᶠ n in atTop, (((t (h (f n))).reindex h).score p).outcome f b) ↔ _
    simp_rw [ih]
    rfl

/-- The unrestricted graph-game dichotomy on a prescribed infinite set,
including the Builder-winning alternative, with no assumed root win. -/
theorem general {d : ℕ} {W : Type} (G : SimpleGraph W) (free : G.CliqueFree 3)
    (vertex : Value (d+1) → W) (H : Set ℕ) (infinite : H.Infinite) (floor : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
      (((increasing ((root d).interleave (root d)) floor).score (edge G vertex)).outcome f false ∨
      PairTurn f (wins G vertex true) true (root d) (root d) floor) := by
  classical
  let h := Nat.nth (· ∈ H)
  have hh : StrictMono h := Nat.nth_strictMono infinite
  let t := increasing ((root d).interleave (root d)) floor
  let q := (t.reindex h).score (edge G vertex)
  obtain ⟨f,hf,pos,neg⟩ := q.realize
  by_cases value : q.value
  · have initial := (reindex t _ h f true).mp (pos value)
    obtain ⟨k,hk,inside⟩ := thinInside G free vertex (h∘f) (hh.comp hf) floor initial
    refine ⟨(h∘f)∘k,(hh.comp hf).comp hk,?_,Or.inr inside⟩
    rintro _ ⟨j,rfl⟩
    exact Nat.nth_mem_of_infinite infinite _
  · refine ⟨h∘f,hh.comp hf,?_,Or.inl ((reindex t _ h f false).mp (neg value))⟩
    rintro _ ⟨j,rfl⟩
    exact Nat.nth_mem_of_infinite infinite _

/-- At height three the inside branch retains a winning subpayoff and
has a genuinely increasing successful history with at least 5/4 cuts. -/
theorem heightThree (G : SimpleGraph V) (free : G.CliqueFree 3) (H : Set ℕ)
    (infinite : H.Infinite) (floor : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f ⊆ H ∧
      (((increasing ((root 2).interleave (root 2)) floor).score (edge G id)).outcome f false ∨
      (RootWin f (Large (markedInside G)) floor ∧ ∃ t : Trace floor,
        G.Adj t.x t.y ∧ t.side=true ∧ 5≤t.leftEvents.count .cut ∧ 4≤t.rightEvents.count .cut)) := by
  obtain ⟨f,hf,sub,left|right⟩ := general G free id H infinite floor
  · exact ⟨f,hf,sub,Or.inl left⟩
  · have initial : PairTurn f (edge G id) true (root 2) (root 2) floor :=
      LabelledGame.outcomeTrue_mono _ (fun _ ok => ok.1) _ right
    obtain ⟨k,hk,live,trace⟩ := W19UnmarkedInsideObstruction.refine free f hf floor initial
    refine ⟨f∘k,hf.comp hk,?_,Or.inr ⟨live,trace⟩⟩
    rintro _ ⟨j,rfl⟩
    exact sub ⟨k j,rfl⟩

end W19ReducedRootDichotomy
