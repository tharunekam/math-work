/- SPDX-License-Identifier: Apache-2.0
The outside payoff terminal argument for arbitrary endpoint scripts and
result types. Adapted from the accepted Erdős 591 proof by @aliuyar1234,
upstream 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19OutsidePivot
import W19ActualCutBalance

namespace W19OutsideAbsorption
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19MarkedCuts W19WeaveTokens

def Outside {A B : Type} (P : Option (A × B × Bool) → Prop) : Prop :=
  ∀ x y b, P (some (x,y,b)) → b=false

/-- A right-active live outside position cannot have an exhausted right
endpoint. The synthetic initial cut accounts for the shift of turn. -/
theorem rightActiveImpossible {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (bad : ¬P none) (direction : Outside P) (p : Script A) (q : Script B)
    (quiet : Plain q) (a : ℕ) : ¬ PairTurn f P false p q a := by
  intro win
  obtain ⟨x,y,b,_,r,_,good,hl,hr,woven,_⟩ := completePairPosition f P bad (.cut p) q a win
  have leftRight := W19ActualCutBalance.balance woven
  have hc := plainNoCuts q quiet hr
  cases hl with
  | cut hl =>
    simp [direction x y b good,hc] at leftRight

/-- Before the middle pivot, if its next first-view cut is mandatory,
then the returning left opponent cannot have exhausted its own marks. -/
theorem returnRequired {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (bad : ¬P none) (direction : Outside P) (p : Script A) (q : Script B)
    (quiet : Plain p) (must : Mandatory q) (a : ℕ) : ¬ PairTurn f P true p q a := by
  intro win
  obtain ⟨x,y,b,l,r,s,good,hl,hr,woven,sorted⟩ := completePairPosition f P bad p q a win
  have leftRight := W19ActualCutBalance.balance woven
  have hc := plainNoCuts p quiet hl
  have low : (0 :: s.filterMap Event.number).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun j hj => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp sorted).1 j hj),
      (List.pairwise_cons.mp sorted).2⟩
  have pos := must hr (low.sublist (woven.localNumbers.2.cons_cons 0))
  simp [direction x y b good,hc] at leftRight
  omega

private theorem finishForce {A L : Type} (p : Script A) (k : A → Option L)
    (P : Option L → Prop) (hb : ¬ P none) (f : ℕ → ℕ) (last : ℕ)
    (h : ((increasing (p.finish k none) last).score P).outcome f true) :
    Force f (fun x => P (k x)) p := by
  induction p generalizing last with
  | done => exact h
  | cut => exact False.elim (hb h)
  | architect t ih =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ih i last hi⟩
  | builder t ih =>
    change ∀ᶠ i in atTop, ((if last < f i then increasing ((t (f i)).finish k none) (f i)
      else LabelledGame.terminal none).score P).outcome f true at h
    filter_upwards [h] with i hi
    split at hi
    · exact ih _ _ hi
    · exact False.elim (hb hi)

private def Keeps {A : Type} (f : ℕ → ℕ) (P : A → Prop) : LabelledGame A → Prop
  | .terminal x => P x
  | .architect t => ∀ n, Keeps f P (t n)
  | .builder t => ∀ᶠ k in atTop, Keeps f P (t (f k))

private theorem keepsFinish {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (k : A → B) (bad : B) (hb : Q bad) (h : Keep f P p)
    (hk : ∀ x, P x → Q (k x)) : Keeps f Q (p.finish k bad) := by
  induction p with
  | done x => exact hk x h
  | cut => exact hb
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

private theorem keepsUntil {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (q : Script A) (stop : A → LabelledGame B) (resume : Script A → LabelledGame B)
    (hs : ∀ x, P x → Keeps f Q (stop x))
    (hr : ∀ t, Keep f P t → Keeps f Q (resume t)) (h : Keep f P q) :
    Keeps f Q (q.untilCut stop resume) := by
  induction q with
  | done x => exact hs x h
  | cut t => exact hr t h
  | architect t ih => exact fun n => ih n (h n)
  | builder t ih => exact h.mono fun n hn => ih _ hn

def pairProperty {A B : Type} (P : A → Prop) (Q : B → Prop) :
    Option (A × B × Bool) → Prop
  | none => True
  | some (x,y,_) => P x ∧ Q y

private theorem keepsInterleave {A B : Type} (f : ℕ → ℕ) (P : A → Prop) (Q : B → Prop)
    (p : Script A) (q : Script B) (hp : Keep f P p) (hq : Keep f Q q) :
    Keeps f (pairProperty P Q) (p.interleave q) := by
  induction p generalizing q with
  | done x => exact keepsFinish _ _ _ _ _ _ trivial hq fun _ hy => ⟨hp,hy⟩
  | architect t ih => exact fun n => ih n q (hp n) hq
  | builder t ih => exact hp.mono fun n hn => ih _ q hn hq
  | cut t ih =>
    apply keepsUntil f Q _ q _ _ _ _ hq
    · intro y hy
      exact keepsFinish _ _ _ _ _ _ trivial hp fun _ hx => ⟨hx,hy⟩
    · exact fun r hr => ih r hp hr

private theorem keepsIncreasing {A : Type} (f : ℕ → ℕ) (P : Option A → Prop)
    (hb : P none) (t : LabelledGame (Option A)) (last : ℕ) (h : Keeps f P t) :
    Keeps f P (increasing t last) := by
  induction t generalizing last with
  | terminal => exact h
  | architect t ih => exact fun n => ih n last (h n)
  | builder t ih =>
    apply h.mono
    intro i hi
    change Keeps f P (if last < f i then _ else _)
    split
    · exact ih _ _ hi
    · exact hb


private theorem keepAll {A : Type} (f : ℕ → ℕ) (p : Script A) : Keep f (fun _ => True) p := by
  induction p with
  | done x => trivial
  | architect t ih => exact ih
  | builder t ih => exact Eventually.of_forall fun n => ih (f n)
  | cut t ih => exact ih

private theorem strengthen {A : Type} (t : LabelledGame A) (f : ℕ → ℕ) (P Q : A → Prop)
    (hp : (t.score P).outcome f true) (hq : Keeps f Q t) :
    (t.score (fun a => P a ∧ Q a)).outcome f true := by
  induction t with
  | terminal a => exact ⟨hp,hq⟩
  | architect t ih => obtain ⟨n,hn⟩ := hp; exact ⟨n,ih n hn (hq n)⟩
  | builder t ih => exact (hp.and hq).mono fun i h => ih _ h.1 h.2

theorem retain {A B : Type} (f : ℕ → ℕ) (p : Script A) (q : Script B) (active : Bool)
    (floor : ℕ) (P : Option (A × B × Bool) → Prop) (U : A → Prop) (V : B → Prop)
    (hp : Keep f U p) (hq : Keep f V q) (win : PairTurn f P active p q floor) :
    PairTurn f (fun t => P t ∧ pairProperty U V t) active p q floor := by
  have hk : Keep f U (if active then p else .cut p) := by cases active <;> exact hp
  exact strengthen _ f _ _ win (keepsIncreasing _ _ trivial _ _ (keepsInterleave _ _ _ _ _ hk hq))

/-- When the right endpoint has played its last marked leaf, a winning
outside pair forces a left value that in turn forces an acceptable right value. -/
theorem nestedForce {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (bad : ¬P none) (direction : Outside P) (p : Script A) (q : Script B)
    (quiet : Plain q) (a : ℕ) (win : PairTurn f P true p q a) :
    Force f (fun x => Force f (fun y => P (some (x,y,false))) q) p := by
  induction p generalizing a with
  | done x => exact finishForce q _ P bad f a win
  | architect t ih =>
    obtain ⟨i,hi⟩ := win
    exact ⟨i,ih i _ hi⟩
  | builder t ih => exact (leftTurnBuilder f P bad q t a win).mono fun _ h => ih _ _ h
  | cut p => exact (rightActiveImpossible f P bad direction p q quiet a win).elim

/-- Preserve the exhausted pair's endpoint promise throughout the still
live AC pair. Its winning branches and terminal labels now guarantee the
same physical A value can force an acceptable B. -/
theorem absorb {A B C : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (Q : Option (A × C × Bool) → Prop) (bad : ¬ P none) (direction : Outside P)
    (x x' : Script A) (y : Script B) (z : Script C) (quiet : Plain y)
    (transfer : Transfers f x x') (active : Bool) (a b : ℕ)
    (ab : PairTurn f P true x y a) (ac : PairTurn f Q active x' z b) :
    PairTurn f (fun t => Q t ∧ pairProperty (fun u => Force f (fun v => P (some (u,v,false))) y)
      (fun _ => True) t) active x' z b := by
  exact retain f x' z active b Q _ _ (transfer _ (nestedForce f P bad direction x y quiet a ab))
    (keepAll f z) ac

end W19OutsideAbsorption
