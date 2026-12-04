/- SPDX-License-Identifier: Apache-2.0
Iterate the middle pivot on its own positive finite height; the first
owner has an independent finite height and the third remains unopened.
The outside recursion adapts the accepted Erdős 591 arrangement of
@aliuyar1234 and the W19 arbitrary finite middle-descent proof.
-/
import W19MixedOutsideCompletion
namespace W19MixedOutsidePivot
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer
  W19PredictedHeader W19NestedFirstCut W19LateCursorStack W19ControlShape W19MarkedCuts
  W19OutsideAbsorption W19OutsideMiddle W19OutsideAdvance W19OutsideTermination
  W19LimitStagePairs W19OmegaRows W19RememberedPlay
noncomputable section

structure Game (d e : ℕ) where
  f : ℕ→ℕ
  mono : StrictMono f
  P : Option (Value (d+1) × Value (e+1) × Bool)→Prop
  Q : Option (Value (d+1) × Carrier × Bool)→Prop
  R : Option (Value (e+1) × Carrier × Bool)→Prop
  badP : ¬P none
  badQ : ¬Q none
  badR : ¬R none
  outP : Outside P
  outQ : Outside Q
  outR : Outside R

def Game.triangle {d e} (g : Game d e) :=
  ∃ x y z,g.P (some (x,y,false)) ∧ g.Q (some (x,z,false)) ∧ g.R (some (y,z,false))

theorem post {d e} (g : Game d e) (x : Port (d+1)) (y : Mark (e+1))
    (phase : After (pending y.stack).flatten) (a b c : ℕ)
    (ab : PairTurn g.f g.P true (x.view false) (y.view false) a)
    (ac : PairTurn g.f g.Q true (x.view true) rootChoice b)
    (bc : PairTurn g.f g.R false (y.view true) rootChoice c) : g.triangle := by
  let ctx : Context (Value (d+1)) (Value (e+1)) Carrier :=
    ⟨g.f,g.mono,g.P,g.Q,g.R,g.badQ,g.badR,g.outQ,y.view false,y.view true,
      transfer y.stack g.f false true y.value⟩
  obtain ⟨u,v,w,bit,p,q,r⟩ := W19MixedOutsideCompletion.fromShared ctx g.badP g.outP _ _
    (transfer x.stack g.f false true x.value)
    (W19OutsidePivot.plain_of_silent _ _ (silentAfter _ phase) _) a b c ab ac bc
  exact ⟨u,v,w,p,q,g.outR v w bit r ▸ r⟩

theorem beforePivot {d e} (g : Game d e) (x : Port (d+1)) (y : Mark (e+1))
    (phase : Before (pending y.stack).flatten) (a b c : ℕ)
    (ab : PairTurn g.f g.P true (x.view false) (y.view false) a)
    (ac : PairTurn g.f g.Q true (x.view true) rootChoice b)
    (bc : PairTurn g.f g.R true (y.view true) rootChoice c) : g.triangle := by
  let al := fun p => PairTurn g.f g.P true p (y.view false)
  let ar := fun p => PairTurn g.f g.Q true p rootChoice
  have acStep : ArchitectStep al := fun _ _ h => h
  rcases W19OutsideAdvance.advance x g.f g.mono al ar (leftTurnBuilder _ _ g.badP _)
    (leftTurnBuilder _ _ g.badQ _) acStep a b (max a (max b c)) ab ac with quiet|⟨x',_,_,ab',ac'⟩
  · exact (returnRequired g.f g.P g.badP g.outP _ _ quiet (mandatoryBefore _ phase) a ab).elim
  · let yl := PairTurn g.f g.P false (x'.view false)
    let yr := fun p => PairTurn g.f g.R true p rootChoice
    have ylStep : ArchitectStep yl := fun _ _ h => h
    have yrStep : ArchitectStep yr := fun _ _ h => h
    obtain ⟨y',joint,_,dec,phase',ab'',bc'⟩ := W19OutsideMiddleStep.advance y phase g.f g.mono yl yr
      (rightTurnBuilder _ _ g.badP _) (leftTurnBuilder _ _ g.badR _) ylStep yrStep x'.value c
      (max x'.value c) ab' bc
    cases joint with
    | false => exact beforePivot g x' y' phase' y'.value x'.value y'.value ab'' ac' bc'
    | true => exact post g x' y' phase' y'.value x'.value y'.value ab'' ac' bc'
termination_by W19BalancedDescent.rank (y.view false)
decreasing_by exact dec

theorem middle {d e} (g : Game d e) (x : Port (d+1)) (m n a b c : ℕ)
    (ab : PairTurn g.f g.P false (x.view false) (node (m+1) (sub e)) a)
    (ac : PairTurn g.f g.Q true (x.view true) rootChoice b)
    (bc : PairTurn g.f g.R true (node (n+1) (sub e)) rootChoice c) : g.triangle := by
  let yl := PairTurn g.f g.P false (x.view false)
  let yr := fun p => PairTurn g.f g.R true p rootChoice
  have al : ArchitectStep yl := fun _ _ h => h
  have ar : ArchitectStep yr := fun _ _ h => h
  let s : Stack (e+1) (e+1) := .root
  have hl : yl ((sub (e+1) true).bind (render s false)) a := by
    change yl ((sub (e+1) true).bind done) _
    rw [W19OutsideRoot.bindDone]
    exact ⟨m,ab⟩
  have hr : yr ((sub (e+1) true).bind (render s true)) c := by
    change yr ((sub (e+1) true).bind done) _
    rw [W19OutsideRoot.bindDone]
    exact ⟨n,bc⟩
  obtain ⟨y,joint,_,ph,p,q⟩ := W19OutsideMiddleStep.descendJoint g.f g.mono yl yr
    (rightTurnBuilder _ _ g.badP _) (leftTurnBuilder _ _ g.badR _) al ar (e+1) s ⟨0,rfl⟩
    a c (max a c) hl hr
  cases joint with
  | false => exact beforePivot g x y ph y.value b y.value p ac q
  | true => exact post g x y ph y.value b y.value p ac q

end
end W19MixedOutsidePivot
