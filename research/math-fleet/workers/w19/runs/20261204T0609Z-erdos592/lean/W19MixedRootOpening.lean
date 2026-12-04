/- SPDX-License-Identifier: Apache-2.0
Synchronize the initial physical height in two active observations of a
mixed root and transfer unary predicates through its returning row tag.
The fixed-height scripts originate in the accepted Erdős 591 proof of
@aliuyar1234, OMA commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19LimitStagePairs
import W19OutsideTriangle
namespace W19MixedRootOpening
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19CursorTransfer
  W19RememberedPlay W19LimitStagePairs W19ControlShape W19FinishTransfer W19OmegaRows
noncomputable section

theorem mapId {A : Type} (p : Script A) : sMap id p=p := by
  induction p with
  | done => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

theorem mapLeft {A B C} (p : Script A) (q : Script B) (j : A→C) (P : Option (C×B×Bool)→Prop)
    (f : ℕ→ℕ) (side : Bool) (a : ℕ) :
    PairTurn f (P ∘ bothMap j id) side p q a ↔ PairTurn f P side (sMap j p) q a := by
  simpa only [mapId] using turnMap p q j id P f side a

theorem mapRight {A B C} (p : Script A) (q : Script B) (j : B→C) (P : Option (A×C×Bool)→Prop)
    (f : ℕ→ℕ) (side : Bool) (a : ℕ) :
    PairTurn f (P ∘ bothMap id j) side p q a ↔ PairTurn f P side p (sMap j q) a := by
  simpa only [mapId] using turnMap p q id j P f side a

theorem forceMap {A B} (p : Script A) (j : A→B) (f : ℕ→ℕ) (U : B→Prop) :
    Force f U (sMap j p) ↔ Force f (U∘j) p := by
  induction p with
  | done => rfl
  | cut t ih => exact ih
  | architect t ih => exact exists_congr ih
  | builder t ih => exact eventually_congr (Eventually.of_forall fun i => ih (f i))

theorem keepMap {A B} (p : Script A) (j : A→B) (f : ℕ→ℕ) (U : B→Prop) :
    Keep f U (sMap j p) ↔ Keep f (U∘j) p := by
  induction p with
  | done => rfl
  | cut t ih => exact ih
  | architect t ih => exact forall_congr' ih
  | builder t ih => exact eventually_congr (Eventually.of_forall fun i => ih (f i))

theorem choiceTransfer (f : ℕ→ℕ) : Transfers f rootChoice rootChoice := by
  intro U h
  exact h.mono fun i hi => (keepMap _ _ f U).mpr
    (W19OutsideRoot.rootTransfer f (f i) _ ((forceMap _ _ f U).mp hi))

/-- The two observations may have different polarities, floors or payoffs.
The selected physical height is the shared Builder value, strictly above
an arbitrary current global bound. -/
theorem openBoth (f : ℕ→ℕ) (hf : StrictMono f) (L R : Script Carrier→ℕ→Prop)
    (bl : BuilderStep f L) (br : BuilderStep f R) (a b floor : ℕ)
    (l : L rootChoice a) (r : R rootChoice b) :
    ∃ d>floor, L (sMap (pack d) (root d)) d ∧ R (sMap (pack d) (root d)) d := by
  have high : ∀ᶠ i in atTop,floor<f i := (eventually_gt_atTop floor).mono fun i hi => hi.trans_le (hf.id_le i)
  obtain ⟨i,hi,hl,hr⟩ := (high.and ((bl _ a l).and (br _ b r))).exists
  exact ⟨f i,hi,hl,hr⟩

end
end W19MixedRootOpening
