/- SPDX-License-Identifier: Apache-2.0
A winning root without a winning constant record forces arrival at a
splitting Builder node in finitely many moves. The stopping tree keeps
the original moves up to the first such node.
-/
import W19DivergingSequence
namespace W19SplittingBarrier
open Filter W19GamePrediction W19DivergingBuilder
noncomputable section
open Classical

def stop {A C : Type} (P : A→Prop) (color : A→C) : LabelledGame A → PairGame
  | .terminal _ => .terminal False
  | .architect t => .architect fun n => stop P color (t n)
  | .builder t => if Nonempty (Split P color t) then .terminal True else .builder fun n => stop P color (t n)

theorem forced {A C : Type} [Inhabited C] (t : LabelledGame A) (P : A→Prop) (color : A→C)
    (win : (t.score P).value) (miss : ∀ c,¬(t.score (fiber P color c)).value) :
    (stop P color t).value := by
  classical
  induction t with
  | terminal a => exact (miss (color a) ⟨win,rfl⟩).elim
  | architect kids ih =>
    obtain ⟨n,good⟩ := win
    exact ⟨n,ih n good (fun c yes => miss c ⟨n,yes⟩)⟩
  | builder kids ih =>
    let good (n : ℕ) : Prop := ∃ c,((kids n).score (fiber P color c)).value
    by_cases s : Nonempty (Split P color kids)
    · simp [stop,s,PairGame.value]
    rw [stop,if_neg s]
    by_cases common : ∀ᶠ n in hyperfilter ℕ,good n
    · let obs (n : ℕ) := if h : good n then h.choose else default
      have selected : ∀ᶠ n in hyperfilter ℕ,((kids n).score (fiber P color (obs n))).value :=
        common.mono fun n h => by simpa [obs,h] using h.choose_spec
      apply False.elim (s ⟨⟨obs,selected,?_⟩⟩)
      intro c
      apply Ultrafilter.compl_mem_iff_notMem.mpr
      intro full
      exact miss c ((selected.and full).mono fun n h => h.2 ▸ h.1)
    · have scarce : ∀ᶠ n in hyperfilter ℕ,¬good n := Ultrafilter.compl_mem_iff_notMem.mpr common
      exact (win.and scarce).mono fun n h => ih n h.1 (fun c yes => h.2 ⟨c,yes⟩)

theorem actual {A C : Type} [Inhabited C] (t : LabelledGame A) (P : A→Prop)
    (color : A→C) (f : ℕ→ℕ) (win : (t.score P).outcome f true)
    (miss : ¬∃ (s : ℕ→ℕ) (c : C),StrictMono s ∧ (t.score (fiber P color c)).outcome (f∘s) true) :
    ∃ g : ℕ→ℕ,StrictMono g ∧ (stop P color (t.reindex f)).outcome g true := by
  have fromId (p : PairGame) (w : p.outcome id true) : p.value := by
    induction p with
    | terminal => exact w
    | architect t ih =>
      obtain ⟨k,h⟩ := w
      exact ⟨k,ih k h⟩
    | builder t ih => exact Nat.hyperfilter_le_atTop (w.mono fun n v => ih n v)
  have no (c : C) : ¬((t.reindex f).score (fiber P color c)).value := by
    intro yes
    obtain ⟨s,hs,h,_⟩ := ((t.reindex f).score (fiber P color c)).realize
    exact miss ⟨s,c,hs,(reindex_win t _ f s).mp (h yes)⟩
  have val := forced (t.reindex f) P color (fromId _ ((reindex_win t P f id).mpr win)) no
  obtain ⟨g,hg,pos,_⟩ := (stop P color (t.reindex f)).realize
  exact ⟨g,hg,pos val⟩
end
end W19SplittingBarrier
