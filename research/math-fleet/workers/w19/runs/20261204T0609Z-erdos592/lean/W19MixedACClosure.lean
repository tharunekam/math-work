/- SPDX-License-Identifier: Apache-2.0
Close the inside triangle when all remaining AC marks in the physical A
stack precede all remaining AB marks. C completes before any further B
coordinate is committed, respecting the order of the nested BC promise.
-/
import W19MixedACPhase
namespace W19MixedACClosure
open W19PlainFinish W19PlainFinish.Script W19GamePrediction W19CursorTransfer W19MarkedCuts
  W19ControlShape W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening
  W19FinishTransfer W19OutsideMiddle W19LateCursorStack W19MixedInsideBC W19MixedUnaryInside
  W19MixedInsidePlainWing W19MixedInsideBCOpening W19OutsidePivot W19OutsideAbsorption
  W19WeaveTokens W19MixedACPhase W19NestedFirstCut W19PredictedHeader
noncomputable section

abbrev pay {A B} (G : SimpleGraph Carrier) (j : A→Carrier) (k : B→Carrier) := mixedPay G ∘ bothMap j k

def rich {A B C : Type} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : A→Carrier) (k : B→Carrier)
    (l : C→Carrier) (y : Script B) (t : Option (A×C×Bool)) :=
  pay G j l t ∧ pairProperty (fun _=>True) (fun w=>Keep f (fun v=>G.Adj (k v) (l w)) y) t

theorem plainLeft {A C} (f : ℕ→ℕ) (P : Option (A×C×Bool)→Prop) (bad : ¬P none) (ins : Inside P)
    (x : Script A) (px : Plain x) (z : Script C) (a : ℕ) : ¬ PairTurn f P true x z a := by
  intro win
  obtain ⟨u,v,b,l,_,_,ok,hl,_,w,_⟩ := completePairPosition f P bad x z a win
  have bal := W19ActualCutBalance.balance w
  simp [ins _ _ _ ok,plainNoCuts x px hl] at bal

theorem returnC {A C} (f : ℕ→ℕ) (P : Option (A×C×Bool)→Prop) (bad : ¬P none) (ins : Inside P)
    (x : Script A) (mx : Mandatory x) (z : Script C) (a : ℕ) (win : PairTurn f P false x z a) :
    ∃ z' t,PairTurn f P true x z' t := by
  induction z generalizing a with
  | done w => exact (mandatoryBlocksPlain f P bad ins x mx (.done w) trivial a win).elim
  | cut q => exact ⟨q,a,win⟩
  | architect t ih =>
    obtain ⟨i,hi⟩ := win
    exact ih i a hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := (rightTurnBuilder f P bad x t a win).exists
    exact ih _ _ hi

theorem finishC {A C} (f : ℕ→ℕ) (P : Option (A×C×Bool)→Prop) (bad : ¬P none) (ins : Inside P)
    (x : Script A) (px : Plain x) (z : Script C) (a : ℕ) (win : PairTurn f P false x z a) :
    ∃ w,Force f (fun u=>P (some (u,w,true))) x := by
  induction z generalizing a with
  | done w => exact ⟨w,W19OutsideTermination.finishForce x _ P bad f a win⟩
  | cut q => exact (plainLeft f P bad ins x px q a win).elim
  | architect t ih =>
    obtain ⟨i,hi⟩ := win
    exact ih i a hi
  | builder t ih =>
    obtain ⟨i,hi⟩ := (rightTurnBuilder f P bad x t a win).exists
    exact ih _ _ hi

private theorem project {A} (f : ℕ→ℕ) (x : Script A) (P Q : A→Prop) (D : Prop)
    (h : Force f P x) (imp : ∀ u,P u→Q u∧D) : Force f Q x ∧ D := by
  induction x with
  | done u => exact imp u h
  | cut _ ih => exact ih h
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨⟨i,(ih i hi).1⟩,(ih i hi).2⟩
  | builder t ih =>
    obtain ⟨i,hi⟩ := h.exists
    exact ⟨h.mono fun n hn=>(ih (f n) hn).1,(ih (f i) hi).2⟩

/-- At C completion its actual value supplies both endpoint restrictions
needed by the unaltered AB residual. -/
theorem closePlain {A B C} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ)
    (j : A→Carrier) (k : B→Carrier) (l : C→Carrier) (x x' : Script A) (y : Script B) (z : Script C)
    (tx : Transfers f x' x) (px : Plain x') (a c : ℕ) (ab : PairTurn f (pay G j k) true x y a)
    (ac : PairTurn f (rich G f j k l y) false x' z c) : False := by
  obtain ⟨w,force⟩ := finishC f _ (fun h=>h.1.1) (fun _ _ _ h=>h.1.2) x' px z c ac
  obtain ⟨u,v⟩ := project f x' _ (fun s=>G.Adj (j s) (l w)) (Keep f (fun b=>G.Adj (k b) (l w)) y)
    force (fun _ h=>⟨h.1.1,h.2.2⟩)
  have joined := retain f x y true a (pay G j k) _ _ (tx _ u) v ab
  obtain ⟨av,bv,_,_,_,_,ok,_⟩ := completePairPosition f _ (fun h=>h.1.1) x y a joined
  have e0 : G.Adj (j av) (k bv) := ok.1.1
  have e1 : G.Adj (j av) (l w) := ok.2.1
  have e2 : G.Adj (k bv) (l w) := ok.2.2
  exact G.isIndepSet_neighborSet_of_triangleFree free _ e0 e1 e2.ne e2

/-- All (3,n) AC-only excursions, and the terminal C step, in the
physically one-sided A residual. B's original AB script is never advanced. -/
theorem close {H B C} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (k : B→Carrier) (l : C→Carrier) (x : Mark H)
    (phase : W19MixedACPhase.Phase (pending x.stack).flatten) (y : Script B) (z : Script C)
    (a c : ℕ) (ab : PairTurn f (pay G j k) true (x.view false) y a)
    (ac : PairTurn f (rich G f j k l y) false (x.view true) z c) : False := by
  rcases advance x phase with quiet|⟨must,step⟩
  · exact closePlain G free f j k l _ _ y z (transfer x.stack f true false x.value) quiet a c ab ac
  · let Q := rich G f j k l y
    have badQ : ¬Q none := fun h=>h.1.1
    have dir : Inside Q := fun _ _ _ h=>h.1.2
    obtain ⟨z',t,win⟩ := returnC f Q badQ dir _ must z c ac
    let L := fun s=>PairTurn f (pay G j k) true s y
    let R := fun s=>PairTurn f Q true s z'
    have ar : ArchitectStep R := fun _ _ h=>h
    obtain ⟨x',_,phase',dec,p,q⟩ := step f hf L R (leftTurnBuilder _ _ (fun h=>h.1) _) (leftTurnBuilder _ _ badQ _)
      ar a t (max a t) ab win
    exact close G free f hf j k l x' phase' y z' x'.value x'.value p q
termination_by W19BalancedDescent.rank (x.view true)
decreasing_by exact dec

/-- The first B/C region, followed by the physically ordered A region,
is inconsistent with triangle freedom. -/
theorem noReached {H} (G : SimpleGraph Carrier) (free : G.CliqueFree 3) (f : ℕ→ℕ) (hf : StrictMono f)
    (j : Value H→Carrier) (x : Mark H) (phase : W19MixedACPhase.Phase (pending x.stack).flatten) (floor : ℕ)
    (h : Reached G f j (x.view false) (x.view true) floor) : False := by
  obtain ⟨e,_,b,_,ab,C,l,z,a,ac⟩ := W19MixedInsideBCPromise.reduce G f hf j _ _ floor h
  have direct : PairTurn f (pay G j (pack e)) true (x.view false) (b.view true) b.value :=
    LabelledGame.outcomeTrue_mono _ (fun {v} hv=>by cases v <;> exact hv) f ab
  exact close G free f hf j (pack e) l x phase (b.view true) z b.value a direct ac

end
end W19MixedACClosure
