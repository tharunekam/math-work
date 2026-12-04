/- SPDX-License-Identifier: Apache-2.0
Countable diagonal refinement for the actual increasing Builder outcomes.
Each payoff keeps its own winning witnesses on the resulting common
subsequence. No conjunction of the countably many terminal payoffs is needed.
-/
import W19GamePrediction
namespace W19OutcomeFusion
open Filter W19GamePrediction

/-- Every sufficiently late value of g occurs in f at an index at least
its own. This permits g to start with a finite segment outside f's range. -/
def TailRefinement (g f : ℕ→ℕ) : Prop :=
  ∃ N,∀ i≥N,∃ j≥i,g i=f j

theorem outcome (p : PairGame) {f g : ℕ→ℕ} (sub : TailRefinement g f) (b : Bool)
    (h : p.outcome f b) : p.outcome g b := by
  induction p with
  | terminal => exact h
  | architect t ih =>
    cases b with
    | true =>
      obtain ⟨i,hi⟩ := h
      exact ⟨i,ih i hi⟩
    | false => exact fun i => ih i (h i)
  | builder t ih =>
    obtain ⟨N,hN⟩ := sub
    obtain ⟨M,hM⟩ := eventually_atTop.mp h
    apply eventually_atTop.mpr
    refine ⟨max N M,?_⟩
    intro i hi
    obtain ⟨j,hj,e⟩ := hN i ((le_max_left _ _).trans hi)
    have hwin := ih (f j) (hM j (((le_max_right _ _).trans hi).trans hj))
    exact e.symm ▸ hwin

private theorem nested (stages : ℕ→ℕ→ℕ)
    (nextStage : ∀ n i, ∃ j≥i,stages (n+1) i=stages n j)
    (n m : ℕ) (h : n≤m) : ∀ i,∃ j≥i,stages m i=stages n j := by
  induction m,h using Nat.le_induction with
  | base => exact fun i => ⟨i,le_rfl,rfl⟩
  | succ m _ ih =>
    intro i
    obtain ⟨j,hi,e⟩ := nextStage m i
    obtain ⟨l,hj,e'⟩ := ih j
    exact ⟨l,hi.trans hj,e.trans e'⟩

/-- If each game can win along some further subsequence of every offered
subsequence, one diagonal subsequence permits a win in each game. -/
theorem fuse (base : ℕ→ℕ) (games : ℕ→PairGame)
    (dense : ∀ n (s : ℕ→ℕ), StrictMono s →
      ∃ h : ℕ→ℕ,StrictMono h ∧ (games n).outcome (base∘s∘h) true) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ n,(games n).outcome (base∘h) true := by
  classical
  let Stage := {s : ℕ→ℕ // StrictMono s}
  let pick (n : ℕ) (s : Stage) : Stage :=
    ⟨(dense n s.val s.property).choose,(dense n s.val s.property).choose_spec.1⟩
  let seq : ℕ→Stage := Nat.rec (⟨id,strictMono_id⟩ : Stage) fun n s =>
    ⟨s.val∘(pick n s).val,s.property.comp (pick n s).property⟩
  have below (n i : ℕ) : ∃ j≥i,(seq (n+1)).val i=(seq n).val j :=
    ⟨(pick n (seq n)).val i,(pick n (seq n)).property.id_le i,rfl⟩
  let diag (i : ℕ) := (seq i).val i
  have mono : StrictMono diag := by
    apply strictMono_nat_of_lt_succ
    intro i
    obtain ⟨j,hj,e⟩ := below i (i+1)
    exact ((seq i).property (Nat.lt_of_succ_le hj)).trans_eq e.symm
  refine ⟨diag,mono,?_⟩
  intro n
  have stageWin : (games n).outcome (base∘(seq (n+1)).val) true :=
    (dense n (seq n).val (seq n).property).choose_spec.2
  apply outcome (games n) _ true stageWin
  refine ⟨n+1,?_⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := nested (fun t => (seq t).val) below (n+1) i hi i
  exact ⟨j,hj,congrArg base e⟩

end W19OutcomeFusion
