/- SPDX-License-Identifier: Apache-2.0
Force arrival at the barrier and win the distinct exact continuations
at every splitting address on a single sequence of physical Builder moves.
-/
import W19SimultaneousSplits
namespace W19SingleClockBarrier
open Filter W19GamePrediction W19DivergingBuilder W19SimultaneousSplits
open Classical
noncomputable section

def position {A : Type} (u : LabelledGame A) : List ℕ → LabelledGame A
  | [] => u
  | x::xs => position (match u with
    | .terminal a => .terminal a
    | .architect t => t x
    | .builder t => t x) xs

def original {A : Type} (f : ℕ→ℕ) (u : LabelledGame A) : List ℕ → LabelledGame A
  | [] => u
  | x::xs => original f (match u with
    | .terminal a => .terminal a
    | .architect t => t x
    | .builder t => t (f x)) xs

theorem at_reindex {A : Type} (f : ℕ→ℕ) (u : LabelledGame A) (p : List ℕ) :
    position (u.reindex f) p=(original f u p).reindex f := by
  induction p generalizing u with
  | nil => rfl
  | cons x xs ih =>
    cases u with
    | terminal a => exact ih (.terminal a)
    | architect k => exact ih (k x)
    | builder k => exact ih (k (f x))

def siteAt {A C : Type} (P : A→Prop) (color : A→C) : LabelledGame A → Option (Site P color)
  | .terminal _ | .architect _ => none
  | .builder t => if h : Nonempty (Split P color t) then some ⟨t,Classical.choice h⟩ else none

theorem clock {A C : Type} [Inhabited C] (u : LabelledGame A) (P : A→Prop)
    (color : A→C) (f : ℕ→ℕ) (win : (u.score P).outcome f true)
    (miss : ¬∃ (s : ℕ→ℕ) (c : C), StrictMono s ∧ (u.score (fiber P color c)).outcome (f∘s) true) :
    ∃ g : ℕ→ℕ,StrictMono g ∧ (u.score P).outcome (f∘g) true ∧
      (W19SplittingBarrier.stop P color (u.reindex f)).outcome g true ∧
      ∀ (p : List ℕ) (kids : ℕ→LabelledGame A),original f u p=.builder kids →
        Nonempty (Split P color (fun m => (kids (f m)).reindex f)) →
        ∃ c : ℕ→C,∀ n≥Encodable.encode p,
          ((kids (f (g n))).score (fiber P color (c n))).outcome (f∘g) true ∧ ∀ j<n,c n≠c j := by
  have fromId (t : PairGame) (w : t.outcome id true) : t.value := by
    induction t with
    | terminal => exact w
    | architect k ih =>
      obtain ⟨i,h⟩ := w
      exact ⟨i,ih i h⟩
    | builder k ih => exact Nat.hyperfilter_le_atTop (w.mono fun i h => ih i h)
  have no (c : C) : ¬((u.reindex f).score (fiber P color c)).value := by
    intro h
    obtain ⟨s,hs,good,_⟩ := ((u.reindex f).score (fiber P color c)).realize
    exact miss ⟨s,c,hs,(reindex_win u _ f s).mp (good h)⟩
  let sites (i : ℕ) := siteAt P color (position (u.reindex f) ((Encodable.decode (α := List ℕ) i).getD []))
  have val := W19SplittingBarrier.forced (u.reindex f) P color
    (fromId _ ((reindex_win u P f id).mpr win)) no
  obtain ⟨g,hg,hit,allSites⟩ := W19SimultaneousSplits.all _ sites val
  refine ⟨g,hg,PairGame.outcomeSubsequence _ f g hg true win,hit,?_⟩
  intro p kids entry split
  let d : Site P color := ⟨fun m => (kids (f m)).reindex f,Classical.choice split⟩
  have eq : sites (Encodable.encode p)=some d := by
    simp [sites,at_reindex,entry,LabelledGame.reindex,siteAt,split,d]
  refine ⟨fun n => d.split.observed (g n),?_⟩
  intro n hn
  obtain ⟨w,distinct⟩ := allSites _ d eq n hn
  exact ⟨(reindex_win (kids (f (g n))) _ f g).mp w,distinct⟩

end
end W19SingleClockBarrier
