/- SPDX-License-Identifier: Apache-2.0 -/
import W19MixedFirstInversion

/-! A real B turn after an inverted A cut can preserve a finite family
of endpoint-neighborhood restrictions simultaneously. -/
namespace W19MixedInversionReturn
open Filter W19MixedInsideBC W19CursorTransfer W19PlainFinish W19PlainFinish.Script W19GamePrediction W19MarkedCuts W19PredictedHeader
  W19NestedFirstCut W19LateCursorStack W19OutsideMiddle W19OutsidePivot W19ControlShape
  W19MixedJointStart W19LimitStagePairs W19MixedACClosure W19OmegaRows W19FinishTransfer
  W19MixedInsidePlainWing W19MixedUnaryInside W19WeaveTokens
noncomputable section

/-- Complete one right-side segment of the genuine pair strategy, returning
on a real cut and retaining each member of a finite family of Keep conditions. -/
theorem returnKeeping {A B} (f : ℕ→ℕ) (P : Option (A×B×Bool)→Prop) (bad : ¬P none)
    (ins : Inside P) (x : Script A) (must : Mandatory x) (y : Script B)
    (F : Finset (B→Prop)) (a : ℕ) (ab : PairTurn f P false x y a)
    (kept : ∀ D∈F,Keep f D y) :
    ∃ y' t,PairTurn f P true x y' t ∧ ∀ D∈F,Keep f D y' := by
  induction y generalizing a with
  | done b => exact (mandatoryBlocksPlain f P bad ins x must (.done b) trivial a ab).elim
  | cut y => exact ⟨y,a,ab,kept⟩
  | architect s ih =>
    obtain ⟨i,hi⟩ := ab
    exact ih i a hi (fun D hD=>kept D hD i)
  | builder s ih =>
    have all : ∀ᶠ i in atTop,∀ D∈F,Keep f D (s (f i)) :=
      (eventually_all_finset F).mpr kept
    obtain ⟨i,hi,hF⟩ := ((rightTurnBuilder f P bad x s a ab).and all).exists
    exact ih (f i) (f i) hi hF

/-- A finite list of the *distinct retained neighborhoods* suffices. The C
endpoint type and the actual number of physical continuations can be infinite. -/
def FiniteRows {B C} (f : ℕ→ℕ) (E : B→C→Prop) (y : Script B) :=
  ∃ F : Finset (B→Prop),∀ w,Keep f (fun v=>E v w) y → (fun v=>E v w) ∈ F

/-- Execute an inverted real AB-only A cut, then the corresponding B turn,
and resume A on both genuine winning residuals with the new B neighbor promise.
A further AB-visible mark in the unconsumed tail forces B to return at a cut. -/
theorem resume {H B C} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (k : B→Carrier) (l : C→Carrier) (x : Mark H)
    (tail : List HeaderReader) (front : (pending x.stack).flatten=.first::tail)
    (laterAC : ∃ r∈tail,r.reads true=true) (laterAB : ∃ r∈tail,r.reads false=true)
    (y : Script B) (z : Script C) (a c floor : ℕ)
    (ab : PairTurn f (pay G j k) true (x.view false) y a)
    (ac : PairTurn f (rich G f j k l y) false (x.view true) z c)
    (rows : FiniteRows f (fun v w=>G.Adj (k v) (l w)) y) :
    ∃ (x' : Mark H) (n t : ℕ) (y' : Script B) (z' : Script C),floor<x'.value ∧
      (pending x'.stack).flatten=List.replicate n .first ++ tail ∧
      W19BalancedDescent.rank (x'.view false)<W19BalancedDescent.rank (x.view false) ∧
      PairTurn f (pay G j k) true (x'.view false) y' t ∧
      PairTurn f (rich G f j k l y') true (x'.view true) z' x'.value := by
  classical
  obtain ⟨z',x',n,gt,shape,rank,p,q⟩ := W19MixedFirstInversion.cross
    G f hf j k l x tail front laterAC y z a c floor ab ac
  obtain ⟨r,mem,read⟩ := laterAB
  have must : Mandatory (x'.view false) :=
    pendingMandatory x' false ⟨r,shape ▸ List.mem_append_right _ mem,read⟩
  obtain ⟨F,hF⟩ := rows
  let U := F.filter (fun D=>Keep f D y)
  obtain ⟨y',t,p',keeps⟩ := returnKeeping f (pay G j k) (fun h=>h.1) (fun _ _ _ h=>h.2)
    _ must y U x'.value p (fun D h=>(Finset.mem_filter.mp h).2)
  refine ⟨x',n,t,y',z',gt,shape,rank,p',?_⟩
  apply LabelledGame.outcomeTrue_mono _ _ f q
  intro v hv
  cases v with
  | none => exact hv.1.1.elim
  | some w =>
    exact ⟨hv.1,hv.2.1,keeps _ (Finset.mem_filter.mpr ⟨hF _ hv.2.2,hv.2.2⟩)⟩

end
end W19MixedInversionReturn
