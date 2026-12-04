/- SPDX-License-Identifier: Apache-2.0
An outside win on the physical root pair yields a common payoff triangle
at every positive finite height. All three branches retain their original
winning scripts when the two views share a physical root or leaf.
The three-owner arrangement follows @aliuyar1234's accepted height-two
argument for Erdős 591, with the middle descent iterated at every height.
-/
import W19OutsideMiddleStep
import W19OutsideTermination
import W19PositiveRightQuota

namespace W19OutsideTriangle
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer
  W19PredictedHeader W19NestedFirstCut W19LateCursorStack W19ControlShape W19MarkedCuts
  W19OutsideAbsorption W19OutsideMiddle W19OutsideAdvance W19OutsideTermination

structure Game (d : ℕ) where
  f : ℕ → ℕ
  mono : StrictMono f
  P : Option (Value (d+1) × Value (d+1) × Bool) → Prop
  bad : ¬ P none
  outside : Outside P

def Game.triangle {d} (g : Game d) : Prop :=
  ∃ x y z, g.P (some (x,y,false)) ∧ g.P (some (x,z,false)) ∧ g.P (some (y,z,false))

/-- The unique physical middle leaf has been shared and no first-view
mark remains at any outer level. -/
theorem post {d} (g : Game d) (x : Port (d+1)) (y : Mark (d+1))
    (phase : After (pending y.stack).flatten) (a b c : ℕ)
    (ab : PairTurn g.f g.P true (x.view false) (y.view false) a)
    (ac : PairTurn g.f g.P true (x.view true) (root d) b)
    (bc : PairTurn g.f g.P false (y.view true) (root d) c) : g.triangle := by
  let ctx : Context (Value (d+1)) (Value (d+1)) (Value (d+1)) :=
    ⟨g.f,g.mono,g.P,g.P,g.P,g.bad,g.bad,g.outside,y.view false,y.view true,
      transfer y.stack g.f false true y.value⟩
  obtain ⟨u,v,w,bit,p,q,r⟩ := fromShared d ctx g.bad g.outside _ _
    (transfer x.stack g.f false true x.value)
    (W19OutsidePivot.plain_of_silent _ _ (silentAfter _ phase) _) a b c ab ac bc
  exact ⟨u,v,w,p,q,g.outside v w bit r ▸ r⟩

/-- Each first-only middle leaf must be followed by an A return. The
genuine first script of B decreases until its unique shared leaf is played. -/
theorem beforePivot {d} (g : Game d) (x : Port (d+1)) (y : Mark (d+1))
    (phase : Before (pending y.stack).flatten) (a b c : ℕ)
    (ab : PairTurn g.f g.P true (x.view false) (y.view false) a)
    (ac : PairTurn g.f g.P true (x.view true) (root d) b)
    (bc : PairTurn g.f g.P true (y.view true) (root d) c) : g.triangle := by
  let al := fun p => PairTurn g.f g.P true p (y.view false)
  let ar := fun p => PairTurn g.f g.P true p (root d)
  have acStep : ArchitectStep al := fun _ _ h => h
  rcases W19OutsideAdvance.advance x g.f g.mono al ar (leftTurnBuilder _ _ g.bad _)
    (leftTurnBuilder _ _ g.bad _) acStep a b (max a (max b c)) ab ac with quiet|⟨x',_,_,ab',ac'⟩
  · exact (returnRequired g.f g.P g.bad g.outside _ _ quiet (mandatoryBefore _ phase) a ab).elim
  · let yl := PairTurn g.f g.P false (x'.view false)
    let yr := fun p => PairTurn g.f g.P true p (root d)
    have ylStep : ArchitectStep yl := fun _ _ h => h
    have yrStep : ArchitectStep yr := fun _ _ h => h
    obtain ⟨y',joint,_,dec,phase',ab'',bc'⟩ := W19OutsideMiddleStep.advance y phase g.f g.mono yl yr
      (rightTurnBuilder _ _ g.bad _) (leftTurnBuilder _ _ g.bad _) ylStep yrStep x'.value c
      (max x'.value c) ab' bc
    cases joint with
    | false => exact beforePivot g x' y' phase' y'.value x'.value y'.value ab'' ac' bc'
    | true => exact post g x' y' phase' y'.value x'.value y'.value ab'' ac' bc'
termination_by W19BalancedDescent.rank (y.view false)
decreasing_by exact dec

/-- A positive left root quota suffices to start the complete outside
construction. B's first quota is forced positive once A has handed off. -/
theorem fromPositive {d} (g : Game d) (n a : ℕ)
    (seed : PairTurn g.f g.P true (node (n+1) (sub d)) (root d) a) : g.triangle := by
  let L := fun p => PairTurn g.f g.P true p (root d)
  have al : ArchitectStep L := fun _ _ h => h
  obtain ⟨x,_,ab,ac⟩ := W19OutsideRoot.first g.f g.mono L L (leftTurnBuilder _ _ g.bad _)
    (leftTurnBuilder _ _ g.bad _) al n (n+1) a a a seed seed
  have h := show PairTurn g.f g.P false (x.view false) (root d) x.value from ab
  obtain ⟨m,hm⟩ := h
  cases m with
  | zero => exact (rightActiveImpossible _ _ g.bad g.outside _ _ (subFalsePlain (d+1)) _ hm).elim
  | succ m =>
    let yl := PairTurn g.f g.P false (x.view false)
    let yr := fun p => PairTurn g.f g.P true p (root d)
    have al' : ArchitectStep yl := fun _ _ h => h
    have ar' : ArchitectStep yr := fun _ _ h => h
    let s : Stack (d+1) (d+1) := .root
    have hl : yl ((sub (d+1) true).bind (render s false)) x.value := by
      change yl ((sub (d+1) true).bind done) _
      rw [W19OutsideRoot.bindDone]
      exact ⟨m,hm⟩
    have hr : yr ((sub (d+1) true).bind (render s true)) a := by
      change yr ((sub (d+1) true).bind done) _
      rw [W19OutsideRoot.bindDone]
      exact ⟨n,seed⟩
    obtain ⟨y,joint,_,ph,ab',bc⟩ := W19OutsideMiddleStep.descendJoint g.f g.mono yl yr
      (rightTurnBuilder _ _ g.bad _) (leftTurnBuilder _ _ g.bad _) al' ar' (d+1) s ⟨0,rfl⟩
      x.value a (max x.value a) hl hr
    cases joint with
    | false => exact beforePivot g x y ph y.value x.value y.value ab' ac bc
    | true => exact post g x y ph y.value x.value y.value ab' ac bc

/-- Unrestricted outside triangle for any strict subsequence, any natural
floor, and arbitrarily high finite physically nested root programs. -/
theorem outsideTriangle {d} (g : Game d) (a : ℕ)
    (win : PairTurn g.f g.P true (root d) (root d) a) : g.triangle := by
  by_contra noTriangle
  let E := fun x y => g.P (some (x,y,false))
  have noTri : ∀ x y z, E x y → E x z → E y z → False :=
    fun x y z p q r => noTriangle ⟨x,y,z,p,q,r⟩
  have erase : ∀ v, g.P v → W19PlainWingFanning.edge E v := by
    intro v h
    rcases v with _|⟨x,y,b⟩
    · exact (g.bad h).elim
    · exact g.outside x y b h ▸ h
  have graph {i p q a} (h : PairTurn g.f g.P i p q a) : PairTurn g.f (W19PlainWingFanning.edge E) i p q a :=
    LabelledGame.outcomeTrue_mono _ erase g.f h
  have positive := (W19PositiveRightQuota.positiveOpening g.f g.mono d E noTri a (graph win)).1
  obtain ⟨n,hn⟩ := win
  cases n with
  | zero => exact positive (graph hn)
  | succ n => exact noTriangle (fromPositive g n a hn)

end W19OutsideTriangle
