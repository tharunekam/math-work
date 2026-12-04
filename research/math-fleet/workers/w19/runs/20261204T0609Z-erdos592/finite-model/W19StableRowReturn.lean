/- SPDX-License-Identifier: Apache-2.0
A finite bound on half-graphs rules out the ordered obstruction. A genuine
AC strategy supported on the selected C labels resumes with every selected
B return on the same sequence.
-/
import W19RetainedReturnPattern
namespace W19StableRowReturn
open W19InfiniteRowPattern W19RetainedReturnPattern W19PlainFinish W19PlainFinish.Script W19MarkedCuts
  W19FinishTransfer W19GamePrediction W19OutsideAbsorption W19OmegaRows W19MixedACClosure

def NoLadder {A B : Type} (n : ℕ) (R : A→B→Prop) : Prop :=
  ¬ ∃ (c : Fin n→A) (b : Fin n→B),∀ i j,R (c i) (b j) ↔ i<j

private theorem rulesOut {A B : Type} (n : ℕ) (R : A→B→Prop) (stable : NoLadder n R)
    (c : ℕ→A) (b : ℕ→B) : ¬ (∀ i j,R (c i) (b j) ↔ i<j) :=
  fun h => stable ⟨fun i => c i.val,fun j => b j.val,fun i j => h i.val j.val⟩

theorem rectangle (n : ℕ) (R : ℕ→ℕ→Prop) (stable : NoLadder n R)
    (C B : Set ℕ) (ci : C.Infinite) (bi : B.Infinite) (rows : ∀ i∈C,∀ᶠ j in Filter.atTop,j∈B → R i j) :
    ∃ c b,InReservoirs C B c b ∧ ∀ i j,R (c i) (b j) := by
  obtain ⟨c,b,mono,pat⟩ := within R C B ci bi rows
  exact ⟨c,b,mono,pat.resolve_right (rulesOut n R stable c b)⟩

/-- Once AC can force the selected C values, the common retained rectangle
on the actual returning B scripts suffices for the updated BC promise. -/
theorem stableResume {A B C : Type} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f)
    (p : A→Carrier) (q : B→Carrier) (r : C→Carrier) (x : Script A) (must : Mandatory x)
    (y : ℕ→Script B) (floor : ℕ) (ab : PairTurn f (pay G p q) false x (.builder y) floor)
    (w : ℕ→C) (I J : Set ℕ) (hi : I.Infinite) (hj : J.Infinite)
    (rows : ∀ i∈I,Keep f (fun v => G.Adj (q v) (r (w i))) (.builder y))
    (n : ℕ) (stable : NoLadder n (fun (w : C) (s : Script B) => Keep f (fun v => G.Adj (q v) (r w)) s)) :
    ∃ (c b : ℕ→ℕ) (z : ℕ→Script B) (t : ℕ→ℕ),InReservoirs I J c b ∧
      (∀ j,floor<f (b j) ∧ PairTurn f (pay G p q) false x (y (f (b j))) (f (b j)) ∧
        ThroughCut f (y (f (b j))) (f (b j)) (z j) (t j) ∧ PairTurn f (pay G p q) true x (z j) (t j)) ∧
      (∀ i j,Keep f (fun v => G.Adj (q v) (r (w (c i)))) (z j)) ∧
      ∀ (x' : Script A) (s : Script C) (a : ℕ),
        PairTurn f (fun u => pay G p r u ∧ pairProperty (fun _ => True)
          (fun e => e∈Set.range (w∘c)) u) true x' s a →
        ∀ j,PairTurn f (rich G f p q r (z j)) true x' s a := by
  let E (v : B) (e : C) := G.Adj (q v) (r e)
  obtain ⟨c,b,z,t,mono,played,pat⟩ := builderReturns f hf (pay G p q) (fun h => h.1)
    (fun _ _ _ h => h.2) x must y floor ab E w I J hi hj rows
  have rect := pat.resolve_right (rulesOut n _ stable (w∘c) z)
  refine ⟨c,b,z,t,mono,played,rect,?_⟩
  intro x' s a ac j
  apply LabelledGame.outcomeTrue_mono _ _ f ac
  intro u h
  cases u with
  | none => exact h.1.1.elim
  | some tuple =>
    obtain ⟨v,e,side⟩ := tuple
    obtain ⟨i,eq⟩ := h.2.2
    exact ⟨h.1,h.2.1,eq ▸ rect i j⟩
end W19StableRowReturn
