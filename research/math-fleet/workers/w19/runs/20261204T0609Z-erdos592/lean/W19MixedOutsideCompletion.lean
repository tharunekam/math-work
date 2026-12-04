/- SPDX-License-Identifier: Apache-2.0
The third physical height is chosen only when AC and BC are both ready
for its first Builder move. The A-completion alternative uses unary
transfer on the whole, still unopened mixed root.
-/
import W19MixedRootOpening
namespace W19MixedOutsideCompletion
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer
  W19ControlShape W19OutsideAbsorption W19OutsideAdvance W19OutsideTermination
  W19LateCursorStack W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening W19MarkedCuts
noncomputable section

def atHeight {A B} (g : Context A B Carrier) (d : ℕ) : Context A B (Value (d+1)) :=
  ⟨g.f,g.mono,g.P,g.Q∘bothMap id (pack d),g.R∘bothMap id (pack d),g.badQ,g.badR,
    fun x z bit h => g.outsideQ x (pack d z) bit h,g.y,g.y',g.share⟩

theorem promiseAt {A B} (g : Context A B Carrier) (d : ℕ) :
    g.promise∘bothMap id (pack d)=(atHeight g d).promise := by
  funext z
  rcases z with _|⟨x,y,b⟩ <;> rfl

theorem closeAt {A B} (g : Context A B Carrier) (d : ℕ) (h : (atHeight g d).closed) : g.closed := by
  obtain ⟨x,y,z,b,ab,ac,bc⟩ := h
  exact ⟨x,y,pack d z,b,ab,ac,bc⟩

/-- The two physical heights already selected for the first two owners
are unrestricted. This finite third-root continuation needs only right
activity at both incident games. -/
theorem finiteHandoff {A B} (d : ℕ) (g : Context A B (Value (d+1)))
    (p : Script A) (a c : ℕ) (ac : PairTurn g.f g.promise false p (root d) a)
    (bc : PairTurn g.f g.R false g.y' (root d) c) : g.closed := by
  have bad : ¬g.promise none := fun h => g.badQ h.1
  have dir : Outside g.promise := fun u v bit h => g.outsideQ u v bit h.1
  obtain ⟨n,hn⟩ := ac
  obtain ⟨m,hm⟩ := bc
  cases n with
  | zero => exact (rightActiveImpossible _ _ bad dir p _ (subFalsePlain (d+1)) a hn).elim
  | succ n =>
    let L := PairTurn g.f g.promise false p
    let R := PairTurn g.f g.R false g.y'
    have al : W19NestedFirstCut.ArchitectStep L := fun _ _ h => h
    obtain ⟨z,_,l,r⟩ := W19OutsideRoot.first g.f g.mono L R (rightTurnBuilder _ _ bad _)
      (rightTurnBuilder _ _ g.badR _) al n m a c (max a c) hn hm
    apply walkLeft g.f g.promise bad (z.view false) g.closed p z.value l
    · intro u i h
      exact leftDone g u _ _ (transfer z.stack g.f false true z.value) false i z.value h r
    · intro v i h
      exact suffix g z v i z.value h r

theorem fromShared {A B : Type} (g : Context A B Carrier) (Pbad : ¬g.P none) (Pout : Outside g.P)
    (x x' : Script A) (shareA : Transfers g.f x x') (quiet : Plain g.y) (a b c : ℕ)
    (ab : PairTurn g.f g.P true x g.y a) (ac : PairTurn g.f g.Q true x' rootChoice b)
    (bc : PairTurn g.f g.R false g.y' rootChoice c) : g.closed := by
  have bad : ¬g.promise none := fun h => g.badQ h.1
  have keep : PairTurn g.f g.promise true x' rootChoice b :=
    absorb _ _ _ Pbad Pout _ _ _ _ quiet shareA true a b ab ac
  apply walkLeft g.f g.promise bad rootChoice g.closed x' b keep
  · intro u aa win
    exact leftDone g u _ _ (choiceTransfer g.f) false aa c win bc
  · intro p aa live
    obtain ⟨d,_,rightAC,rightBC⟩ := openBoth g.f g.mono (PairTurn g.f g.promise false p)
      (PairTurn g.f g.R false g.y') (rightTurnBuilder _ _ bad _) (rightTurnBuilder _ _ g.badR _)
      aa c (max aa c) live bc
    apply closeAt g d
    apply finiteHandoff d (atHeight g d) p d d
    · rw [←promiseAt]
      exact (mapRight ..).mpr rightAC
    · exact (mapRight ..).mpr rightBC

end
end W19MixedOutsideCompletion
