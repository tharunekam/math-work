/- SPDX-License-Identifier: Apache-2.0
Locate the precise loss of a constant exact terminal observation in a
well-founded game. At one reachable Builder node the selected child
observations escape every single fiber of the natural-number ultrafilter.
The game, value, and reindexing conventions are those of @aliuyar1234
in the accepted Erdős 591 proof, commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19FixedOrEscaping
namespace W19DivergingBuilder
open Filter W19GamePrediction

inductive Reach {A : Type} : LabelledGame A → LabelledGame A → Prop
  | here (t) : Reach t t
  | architect {t : ℕ→LabelledGame A} {n u} (rest : Reach (t n) u) : Reach (.architect t) u
  | builder {t : ℕ→LabelledGame A} {n u} (rest : Reach (t n) u) : Reach (.builder t) u

def fiber {A C : Type} (P : A→Prop) (color : A→C) (c : C) (a : A) := P a ∧ color a=c

structure Split {A C : Type} (P : A→Prop) (color : A→C) (t : ℕ→LabelledGame A) where
  observed : ℕ→C
  winning : ∀ᶠ n in hyperfilter ℕ, ((t n).score (fiber P color (observed n))).value
  leaves : ∀ c,∀ᶠ n in hyperfilter ℕ,observed n≠c

theorem locate {A C : Type} [Inhabited C] (t : LabelledGame A) (P : A→Prop) (color : A→C)
    (win : (t.score P).value) (miss : ∀ c,¬(t.score (fiber P color c)).value) :
    ∃ next : ℕ→LabelledGame A, Reach t (.builder next) ∧ Nonempty (Split P color next) := by
  classical
  induction t with
  | terminal a => exact (miss (color a) ⟨win,rfl⟩).elim
  | architect kids ih =>
    obtain ⟨n,good⟩ := win
    obtain ⟨u,reach,split⟩ := ih n good (fun c yes => miss c ⟨n,yes⟩)
    exact ⟨u,.architect reach,split⟩
  | builder kids ih =>
    by_cases deeper : ∃ n,((kids n).score P).value ∧ ∀ c,¬((kids n).score (fiber P color c)).value
    · obtain ⟨n,good,no⟩ := deeper
      obtain ⟨u,reach,split⟩ := ih n good no
      exact ⟨u,.builder reach,split⟩
    have chooseColor (n : ℕ) (good : ((kids n).score P).value) :
        ∃ c,((kids n).score (fiber P color c)).value := by
      by_contra! no
      exact deeper ⟨n,good,no⟩
    let obs (n : ℕ) := if h : ((kids n).score P).value then (chooseColor n h).choose else default
    have chosen : ∀ᶠ n in hyperfilter ℕ,((kids n).score (fiber P color (obs n))).value := by
      apply win.mono
      intro n hn
      simpa [obs,hn] using (chooseColor n hn).choose_spec
    refine ⟨kids,.here _,⟨⟨obs,chosen,?_⟩⟩⟩
    intro c
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro full
    apply miss c
    exact (chosen.and full).mono fun n h => h.2 ▸ h.1

theorem reindex_win {A : Type} (t : LabelledGame A) (P : A→Prop) (f g : ℕ→ℕ) :
    ((t.reindex f).score P).outcome g true ↔ (t.score P).outcome (f∘g) true := by
  induction t with
  | terminal => rfl
  | architect t ih =>
    change (∃ n,_) ↔ ∃ n,_
    exact exists_congr ih
  | builder t ih =>
    change (∀ᶠ n in atTop,(((t (f (g n))).reindex f).score P).outcome g true) ↔ _
    exact eventually_congr (Filter.Eventually.of_forall fun n => ih (f (g n)))

private theorem of_id (p : PairGame) (win : p.outcome id true) : p.value := by
  induction p with
  | terminal => exact win
  | architect t ih =>
    obtain ⟨k,w⟩ := win
    exact ⟨k,ih k w⟩
  | builder t ih => exact Nat.hyperfilter_le_atTop (win.mono fun n w => ih n w)

theorem from_outcome {A C : Type} [Inhabited C] (t : LabelledGame A) (P : A→Prop)
    (color : A→C) (f : ℕ→ℕ) (win : (t.score P).outcome f true)
    (miss : ¬∃ (s : ℕ→ℕ) (c : C), StrictMono s ∧ (t.score (fiber P color c)).outcome (f∘s) true) :
    ∃ next : ℕ→LabelledGame A,Reach (t.reindex f) (.builder next) ∧ Nonempty (Split P color next) := by
  apply locate _ P color (of_id _ ((reindex_win t P f id).mpr win))
  intro c yes
  obtain ⟨s,hs,h,_⟩ := ((t.reindex f).score (fiber P color c)).realize
  exact miss ⟨s,c,hs,(reindex_win t _ f s).mp (h yes)⟩
end W19DivergingBuilder
