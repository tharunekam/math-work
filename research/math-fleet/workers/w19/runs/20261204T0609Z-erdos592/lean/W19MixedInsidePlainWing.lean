/- SPDX-License-Identifier: Apache-2.0
Inside turn balance forces an unmarked right root whenever the left
physical residual is already plain. This is uniform over the still
undisclosed Builder height and retains the original winning payoff.
-/
import W19MixedOutsideTriangle
import W19NoPlainFirstCut
namespace W19MixedInsidePlainWing
open Filter W19PlainFinish W19PlainFinish.Script W19GamePrediction W19CursorTransfer W19MarkedCuts
  W19WeaveTokens W19ControlShape W19LimitStagePairs W19OmegaRows W19RememberedPlay
  W19MixedRootOpening W19FinishTransfer W19OutsideAbsorption
noncomputable section

def Inside {A B} (P : Option (A×B×Bool)→Prop) := ∀ x y b,P (some (x,y,b)) → b=true

def plainChoice : Script Carrier := .builder fun d => sMap (pack d) (sub (d+1) false)

theorem plainMap {A B} (j : A→B) (p : Script A) (h : Plain p) : Plain (sMap j p) := by
  induction p with
  | done => trivial
  | cut | architect => exact h.elim
  | builder t ih => exact fun i => ih i (h i)

theorem choicePlain : Plain plainChoice := fun d => plainMap _ _ (subFalsePlain (d+1))

theorem plainToRoot (f : ℕ→ℕ) : Transfers f plainChoice rootChoice := by
  intro U h
  exact h.mono fun i hi => (keepMap _ _ f U).mpr
    (W19PlainWingFanning.unmarkedToRoot f (f i) _ ((forceMap _ _ f U).mp hi))

/-- After the synthetic left cut, an inside terminal has exactly the same
number of remaining cuts on its two owner scripts. -/
theorem plainBlocksPositive {A B} (f : ℕ→ℕ) (P : Option (A×B×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (x : Script A) (px : Plain x)
    (y : Script B) (my : Mandatory y) (a : ℕ) : ¬PairTurn f P false x y a := by
  intro live
  obtain ⟨u,v,bit,l,r,s,ok,hl,hr,w,hs⟩ := completePairPosition f P bad (.cut x) y a live
  have ord : (0::s.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun j hj => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp hs).1 j hj),
      (List.pairwise_cons.mp hs).2⟩
  have pos := my hr (ord.sublist (w.localNumbers.2.cons_cons 0))
  have eq := W19ActualCutBalance.balance w
  cases hl with
  | cut hr' =>
    have zero := plainNoCuts x px hr'
    simp [inside _ _ _ ok,zero] at eq
    omega

theorem zeroAtHeight {A} (f : ℕ→ℕ) (P : Option (A×Carrier×Bool)→Prop) (bad : ¬P none)
    (inside : Inside P) (x : Script A) (px : Plain x) (d a : ℕ)
    (w : PairTurn f P false x (sMap (pack d) (root d)) a) :
    PairTurn f P false x (sMap (pack d) (sub (d+1) false)) a := by
  let Q := P ∘ bothMap id (pack d)
  have h : PairTurn f Q false x (root d) a := (mapRight ..).mpr w
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (mapRight ..).mp hn
  | succ m =>
    exact (plainBlocksPositive f Q bad (fun u v b h => inside u (pack d v) b h)
      x px _ (positiveNodeHit _ (subTrueMandatory d) m) a hn).elim

theorem replace {A} (f : ℕ→ℕ) (hf : StrictMono f) (P : Option (A×Carrier×Bool)→Prop)
    (bad : ¬P none) (inside : Inside P) (x : Script A) (px : Plain x) (a : ℕ)
    (wing : PairTurn f P false x rootChoice a) : PairTurn f P false x plainChoice a := by
  have child := rightTurnBuilder f P bad x _ a wing
  have high : ∀ᶠ i in atTop,a<f i := (eventually_gt_atTop a).mono fun i hi => hi.trans_le (hf.id_le i)
  change ∀ᶠ i in atTop, ((if a<f i then increasing ((Script.cut x).interleave
    (sMap (pack (f i)) (sub (f i+1) false))) (f i) else LabelledGame.terminal none).score P).outcome f true
  filter_upwards [child,high] with i hi gt
  rw [if_pos gt]
  exact zeroAtHeight f P bad inside x px (f i) (f i) hi

theorem close {A} (f : ℕ→ℕ) (hf : StrictMono f) (P : Option (A×Carrier×Bool)→Prop)
    (R : Option (Carrier×Carrier×Bool)→Prop) (bad : ¬P none) (badR : ¬R none) (inside : Inside P)
    (x : Script A) (px : Plain x) (a c : ℕ) (wing : PairTurn f P false x rootChoice a)
    (base : PairTurn f R true rootChoice rootChoice c) :
    ∃ u v w side,P (some (u,v,true)) ∧ P (some (u,w,true)) ∧ R (some (v,w,side)) := by
  have plainWin := replace f hf P bad inside x px a wing
  exact W19PositiveRightQuota.commonNeighborFromPlainHandoffs f hf x x
    (W19NoPlainFirstCut.plainTransfer f x px) plainChoice rootChoice plainChoice rootChoice
    choicePlain choicePlain (plainToRoot f) (plainToRoot f) P P R bad bad badR a a c true
    plainWin plainWin base

end
end W19MixedInsidePlainWing
