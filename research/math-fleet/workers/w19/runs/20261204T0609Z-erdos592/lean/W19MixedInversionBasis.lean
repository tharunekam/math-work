/- SPDX-License-Identifier: Apache-2.0 -/
import W19MixedInversionReturn

/-! A finite family of retained subsets can cover infinitely many different
BC neighborhoods. Only C outcomes of the actual AC winning strategy require
this cover; it can be incorporated into that strategy's terminal payoff. -/
namespace W19MixedInversionBasis
open W19MarkedCuts W19PlainFinish W19PlainFinish.Script W19GamePrediction W19FinishTransfer
  W19MixedInsideBC W19ControlShape W19MixedACClosure W19LimitStagePairs W19OmegaRows
  W19OutsideAbsorption W19MixedInversionReturn
noncomputable section

def covered {B C : Type} (E : B→C→Prop) (D : Finset (B→Prop)) (w : C) :=
  ∃ P∈D,∀ v,P v→E v w

private theorem keepMono {B} (f : ℕ→ℕ) (y : Script B) (P Q : B→Prop)
    (imp : ∀ v,P v→Q v) (h : Keep f P y) : Keep f Q y := by
  induction y with
  | done v => exact imp v h
  | architect s ih => exact fun i=>ih i (h i)
  | cut t ih => exact ih h
  | builder s ih => exact h.mono fun i hi=>ih (f i) hi

/-- From the post-cross AB-right/AC-left state, return B while the actual
AC strategy can insist on a covered C terminal. All surviving basis predicates
still hold on B after this entire segment, so AC inherits the correct rich
payoff for the new B residual. A singleton family gives the rectangle case. -/
theorem after {A B C} (G : SimpleGraph Carrier) (f : ℕ→ℕ)
    (j : A→Carrier) (k : B→Carrier) (l : C→Carrier)
    (x x' : Script A) (y : Script B) (z : Script C) (a c : ℕ) (mx : Mandatory x)
    (D : Finset (B→Prop)) (kept : ∀ P∈D,Keep f P y)
    (ab : PairTurn f (pay G j k) false x y a)
    (ac : PairTurn f (fun t=>pay G j l t ∧ pairProperty (fun _=>True)
      (covered (fun v w=>G.Adj (k v) (l w)) D) t) true x' z c) :
    ∃ y' t,PairTurn f (pay G j k) true x y' t ∧
      PairTurn f (rich G f j k l y') true x' z c := by
  obtain ⟨y',t,p,hD⟩ := returnKeeping f (pay G j k) (fun h=>h.1) (fun _ _ _ h=>h.2)
    x mx y D a ab kept
  refine ⟨y',t,p,?_⟩
  apply LabelledGame.outcomeTrue_mono _ _ f ac
  intro s h
  cases s with
  | none => exact h.1.1.elim
  | some w =>
    obtain ⟨P,hP,sub⟩ := h.2.2
    exact ⟨h.1,h.2.1,keepMono f y' P _ sub (hD P hP)⟩

/-- It is sufficient for all previously retained BC rows to contain a retained
basis member; those rows need not be equal to any member of the family. -/
theorem ofCover {A B C} (G : SimpleGraph Carrier) (f : ℕ→ℕ)
    (j : A→Carrier) (k : B→Carrier) (l : C→Carrier)
    (x x' : Script A) (y : Script B) (z : Script C) (a c : ℕ) (mx : Mandatory x)
    (D : Finset (B→Prop)) (kept : ∀ P∈D,Keep f P y)
    (cover : ∀ w,Keep f (fun v=>G.Adj (k v) (l w)) y →
      covered (fun v w=>G.Adj (k v) (l w)) D w)
    (ab : PairTurn f (pay G j k) false x y a)
    (ac : PairTurn f (rich G f j k l y) true x' z c) :
    ∃ y' t,PairTurn f (pay G j k) true x y' t ∧
      PairTurn f (rich G f j k l y') true x' z c := by
  apply after G f j k l x x' y z a c mx D kept ab
  apply LabelledGame.outcomeTrue_mono _ _ f ac
  intro s h
  cases s with
  | none => exact h.1.1.elim
  | some w => exact ⟨h.1,h.2.1,cover _ h.2.2⟩

end
end W19MixedInversionBasis
