/- SPDX-License-Identifier: Apache-2.0
First B/C alternation of the inside game. The B position is shared by
BC and AB, and the C position by BC and AC. Both A continuations stay
literally fixed throughout. The physical cursor/port methods extend the
height-two foundation of @aliuyar1234, accepted Erdős 591 at OMA
618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19MixedUnaryInside
namespace W19MixedInsideBC
open W19PlainFinish W19PlainFinish.Script W19GamePrediction W19CursorTransfer W19MarkedCuts
  W19WeaveTokens W19ControlShape W19LimitStagePairs W19OmegaRows W19RememberedPlay
  W19MixedRootOpening W19FinishTransfer W19OutsideAbsorption W19MixedInsidePlainWing
  W19MixedUnaryInside W19OutsideMiddle W19OutsideAdvance W19LateCursorStack
  W19PredictedHeader W19NestedFirstCut
noncomputable section

/-- Right-active inside play requires equally many remaining cuts. -/
theorem mandatoryBlocksPlain {A B} (f : ℕ→ℕ) (P : Option (A×B×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (x : Script A) (mx : Mandatory x)
    (y : Script B) (py : Plain y) (a : ℕ) : ¬PairTurn f P false x y a := by
  intro live
  obtain ⟨u,v,bit,l,r,s,ok,hl,hr,w,hs⟩ := completePairPosition f P bad (.cut x) y a live
  have ord : (0::s.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun j hj => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp hs).1 j hj),
      (List.pairwise_cons.mp hs).2⟩
  have sorted := ord.sublist (w.localNumbers.1.cons_cons 0)
  have zero := plainNoCuts _ py hr
  have eq := W19ActualCutBalance.balance w
  cases hl with
  | cut read =>
    have pos := mx read sorted
    simp [inside _ _ _ ok,zero] at eq
    omega

/-- The B leaf on which both of its incident edges switch has actually
been played. BC's future B-script is plain, while the two A scripts
are the original input scripts. -/
def Finished {A} {B C : ℕ} (f : ℕ→ℕ)
    (P : Option (A×Value B×Bool)→Prop) (Q : Option (A×Value C×Bool)→Prop)
    (R : Option (Value B×Value C×Bool)→Prop) (x x' : Script A) (lower : ℕ) :=
  ∃ (b : Mark B) (c : Port C) (ac : ℕ), lower<b.value ∧ After (pending b.stack).flatten ∧
    Plain (b.view false) ∧ PairTurn f P true x (b.view true) b.value ∧
    PairTurn f Q false x' (c.view true) ac ∧ PairTurn f R false (b.view false) (c.view false) b.value

/-- Repeated one-sided BC cuts terminate at the actual shared B pivot.
When B owes its pivot, C cannot run out of BC marks on a winning inside
play. Rank decreases on B's original BC script, through arbitrary
finite physical subtrees, even when their child quotas are adaptive. -/
theorem alternate {A} {B C : ℕ} (f : ℕ→ℕ) (hf : StrictMono f)
    (P : Option (A×Value B×Bool)→Prop) (Q : Option (A×Value C×Bool)→Prop)
    (R : Option (Value B×Value C×Bool)→Prop) (badP : ¬P none) (badQ : ¬Q none)
    (badR : ¬R none) (inside : Inside R) (x x' : Script A) (b : Mark B) (c : Port C)
    (pre : Before (pending b.stack).flatten) (ab ac bc lower : ℕ)
    (p : PairTurn f P false x (b.view true) ab) (q : PairTurn f Q false x' (c.view true) ac)
    (r : PairTurn f R true (b.view false) (c.view false) bc) : Finished f P Q R x x' lower := by
  let L := fun s => PairTurn f R true s (c.view false)
  let T := PairTurn f P false x
  have al : ArchitectStep L := fun _ _ h => h
  have at' : ArchitectStep T := fun _ _ h => h
  let bound := max lower (max ab (max ac bc))
  obtain ⟨b',j,gt,dec,phase,r',p'⟩ := W19OutsideMiddleStep.advance b pre f hf L T
    (leftTurnBuilder _ _ badR _) (rightTurnBuilder _ _ badP _) al at' bc ab bound r p
  cases j with
  | true => exact ⟨b',c,ac,(le_max_left ..).trans_lt gt,phase,
      W19OutsidePivot.plain_of_silent _ _ (silentAfter _ phase) _,p',q,r'⟩
  | false =>
    let U := PairTurn f R false (b'.view false)
    let V := PairTurn f Q false x'
    have au : ArchitectStep U := fun _ _ h => h
    rcases W19OutsideAdvance.advance c f hf U V (rightTurnBuilder _ _ badR _) (rightTurnBuilder _ _ badQ _)
      au b'.value ac (max b'.value ac) r' q with quiet|⟨c',_,_,r'',q'⟩
    · exact (mandatoryBlocksPlain f R badR inside _ (mandatoryBefore _ phase) _ quiet b'.value r').elim
    · exact alternate f hf P Q R badP badQ badR inside x x' b' c' phase
        b'.value c'.value c'.value lower p' q' r''
termination_by W19BalancedDescent.rank (b.view false)
decreasing_by exact dec

end
end W19MixedInsideBC
