/- SPDX-License-Identifier: Apache-2.0
After B's pivot the inside BC game has no remaining marks in either
projection. Absorb its terminal edge into AC as a nested C-then-B
restriction on the actual AB continuation. The order of the quantifiers
is essential. No reordering of the physical B and C coordinates is used.
-/
import W19MixedJointStart
namespace W19MixedInsideBCPromise
open W19PlainFinish W19PlainFinish.Script W19GamePrediction W19CursorTransfer W19MarkedCuts
  W19ControlShape W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening
  W19FinishTransfer W19OutsideMiddle W19OutsideAdvance W19LateCursorStack W19MixedInsideBC
  W19MixedUnaryInside W19MixedInsidePlainWing W19MixedInsideBCOpening W19MixedJointStart
  W19OutsidePivot W19OutsideAbsorption W19WeaveTokens
noncomputable section

/-- A live right-active inside pair with a plain B endpoint has no BC
mark on C at any open frame of its actual physical stack. -/
theorem silentC {B H} (f : ℕ→ℕ) (R : Option (B×Value H×Bool)→Prop) (bad : ¬R none)
    (ins : Inside R) (y : Script B) (plain : Plain y) (c : Port H) (a : ℕ)
    (bc : PairTurn f R false y (c.view false) a) : Silent c.stack false := by
  intro rs hm r hr
  by_contra red
  have isTrue : r.reads false=true := Bool.eq_true_of_not_eq_false red
  have req : Mandatory (c.view false) := by
    intro s x read sorted
    exact pendingMandatory ⟨c.stack,c.value⟩ false
      ⟨r,List.mem_flatten.mpr ⟨rs,hm,hr⟩,isTrue⟩ read sorted
  exact plainBlocksPositive f R bad ins y plain _ req a bc

/-- The plain right endpoint C is quantified first. Its physical value
then determines the required predicate on the B decoration used by AB. -/
theorem nested {B C} (f : ℕ→ℕ) (R : Option (B×C×Bool)→Prop) (bad : ¬R none)
    (y y' : Script B) (ty : Transfers f y y') (z z' : Script C) (tz : Transfers f z z')
    (quiet : Plain z) (a : ℕ) (bc : PairTurn f R false y z a) :
    Keep f (fun w=>Keep f (fun v=>R (some (v,w,true))) y') z' := by
  apply tz
  clear tz
  induction z generalizing a with
  | done w => exact ty _ (W19OutsideTermination.finishForce y _ R bad f a bc)
  | cut | architect => exact quiet.elim
  | builder t ih =>
    exact (rightTurnBuilder f R bad y t a bc).mono fun i hi=>ih (f i) (quiet _) _ hi

private theorem unrestricted {A} (f : ℕ→ℕ) (x : Script A) : Keep f (fun _=>True) x := by
  induction x with
  | done => trivial
  | builder _ ih => exact Filter.Eventually.of_forall fun i=>ih (f i)
  | architect _ ih => exact ih
  | cut _ ih => exact ih

/-- Retain the original AC terminal and its full, ordered BC
neighbourhood restriction in a single winning AC residual. -/
theorem absorb {A B C} (f : ℕ→ℕ) (Q : Option (A×C×Bool)→Prop) (R : Option (B×C×Bool)→Prop)
    (bad : ¬R none) (x : Script A) (y y' : Script B) (ty : Transfers f y y')
    (z z' : Script C) (tz : Transfers f z z') (quiet : Plain z) (a b : ℕ)
    (ac : PairTurn f Q false x z' a) (bc : PairTurn f R false y z b) :
    PairTurn f (fun t=>Q t ∧ pairProperty (fun _=>True) (fun w=>Keep f (fun v=>R (some (v,w,true))) y') t)
      false x z' a :=
  retain f x z' false a Q _ _ (unrestricted f x) (nested f R bad y y' ty z z' tz quiet b bc) ac

/-- All future graph constraints from BC have been moved into the original
AC game. Any actual C terminal in that game supplies a Keep-restriction
on the *unchanged* AB script at B. -/
def Reduced {A} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : A→Carrier) (x x' : Script A) (floor : ℕ) :=
  ∃ e>floor,∃ (b : Mark (e+1)), After (pending b.stack).flatten ∧
    PairTurn f (row G j e) true x (b.view true) b.value ∧
    ∃ (C : Type) (k : C→Carrier) (z : Script C) (a : ℕ),PairTurn f
      (fun t=> (mixedPay G ∘ bothMap j k) t ∧ pairProperty (fun _=>True)
        (fun w=>Keep f (fun v=>G.Adj (pack e v) (k w)) (b.view true)) t) false x' z a

theorem reduce {A} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f) (j : A→Carrier)
    (x x' : Script A) (floor : ℕ) (h : Reached G f j x x' floor) : Reduced G f j x x' floor := by
  obtain ⟨e,gt,initial|opened⟩ := h
  · obtain ⟨b,a,_,after,plain,ab,ac,bc⟩ := initial
    have live := replace f hf (atVertex G (pack e)) (fun h=>h.1) (fun _ _ _ h=>h.2) _ plain _ bc
    let rb : Option (Value (e+1)×Carrier×Bool)→Prop := fun t => match t with
      | none => False
      | some (v,w,_)=>G.Adj (pack e v) w
    have graph : PairTurn f rb false (b.view false) plainChoice b.value :=
      LabelledGame.outcomeTrue_mono _ (fun {v} h=>by cases v <;> exact h.1) f live
    exact ⟨e,gt,b,after,ab,Carrier,id,rootChoice,a,
      absorb f _ rb (fun h=>h) _ _ _ (transfer b.stack f false true b.value) plainChoice rootChoice
        (plainToRoot f) choicePlain a b.value ac graph⟩
  · obtain ⟨d,_,b,c,a,_,after,plain,ab,ac,bc⟩ := opened
    have quiet := plain_of_silent c.stack false (silentC f _ (fun h=>h.1) (fun _ _ _ h=>h.2) _ plain c _ bc) c.value
    let rb : Option (Value (e+1)×Value (d+1)×Bool)→Prop :=
      fun t => match t with
      | none => False
      | some (v,w,_)=>G.Adj (pack e v) (pack d w)
    have graph : PairTurn f rb false (b.view false) (c.view false) b.value :=
      LabelledGame.outcomeTrue_mono _ (fun {v} h=>by cases v <;> exact h.1) f bc
    have direct : PairTurn f (mixedPay G ∘ bothMap j (pack d)) false x' (c.view true) a :=
      LabelledGame.outcomeTrue_mono _ (fun {v} h=>by cases v <;> exact h) f ac
    exact ⟨e,gt,b,after,ab,Value (d+1),pack d,c.view true,a,
      absorb f _ rb (fun h=>h) _ _ _ (transfer b.stack f false true b.value) _ _
        (transfer c.stack f false true c.value) quiet a b.value direct graph⟩

end
end W19MixedInsideBCPromise
