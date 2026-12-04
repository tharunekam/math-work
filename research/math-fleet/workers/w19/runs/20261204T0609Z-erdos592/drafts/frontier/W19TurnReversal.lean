/- SPDX-License-Identifier: Apache-2.0
Exchanging which endpoint is written first switches the active orientation
and negates the final side bit, but changes no move, clock, or actual payoff.
This allows the plain-right-finish theorem to apply to an actual left source.
-/
import W19FinishTransfer
namespace W19TurnReversal
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer

def flipPay {A B : Type} (P : Option (A × B × Bool) → Prop) : Option (B × A × Bool) → Prop
  | none => P none
  | some (y,x,b) => P (some (x,y,!b))

theorem flipTwice {A B : Type} (P : Option (A × B × Bool) → Prop) : flipPay (flipPay P)=P := by
  funext z
  rcases z with _|⟨x,y,b⟩
  · rfl
  · cases b <;> rfl

private theorem scoreFinish {A B : Type} (P : Option (A × B × Bool) → Prop) (q : Script B)
    (x : A) (b : Bool) (a : ℕ) :
    (increasing (q.finish (fun y => some (x,y,b)) none) a).score P =
    (increasing (q.finish (fun y => some (y,x,!b)) none) a).score (flipPay P) := by
  induction q generalizing a with
  | done y => cases b <;> rfl
  | cut => rfl
  | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n a)
  | builder t ih =>
    apply congrArg PairGame.builder
    funext n
    by_cases e : a<n
    · simpa only [finish,increasing,if_pos e,LabelledGame.score] using ih n n
    · simp only [finish,increasing,if_neg e,LabelledGame.score,flipPay]

private theorem scoreFinishOther {A B : Type} (P : Option (A × B × Bool) → Prop) (p : Script A)
    (y : B) (b : Bool) (a : ℕ) :
    (increasing (p.finish (fun x => some (x,y,b)) none) a).score P =
    (increasing (p.finish (fun x => some (y,x,!b)) none) a).score (flipPay P) := by
  have h := (scoreFinish (flipPay P) p y (!b) a).symm
  simpa only [Bool.not_not,flipTwice] using h

/-- Equality of scored clocked games, before choosing a subsequence or a winner. -/
theorem scoreReversal {A B : Type} (P : Option (A × B × Bool) → Prop) (p : Script A) (q : Script B) (a : ℕ) :
    (increasing (p.interleave q) a).score P =
    (increasing ((cut q).interleave p) a).score (flipPay P) := by
  induction p generalizing q a with
  | done x => exact scoreFinish P q x false a
  | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n q a)
  | builder t ih =>
    apply congrArg PairGame.builder
    funext n
    by_cases e : a<n
    · simpa only [interleave,untilCut,increasing,if_pos e,LabelledGame.score] using ih n q n
    · simp only [interleave,untilCut,increasing,if_neg e,LabelledGame.score,flipPay]
  | cut p ih =>
    induction q generalizing a with
    | done y => exact scoreFinishOther P p y true a
    | cut s => exact ih s a
    | architect t iq => exact congrArg PairGame.architect (funext fun n => iq n a)
    | builder t iq =>
      apply congrArg PairGame.builder
      funext n
      by_cases e : a<n
      · simpa only [interleave,untilCut,increasing,if_pos e,LabelledGame.score] using iq n n
      · simp only [interleave,untilCut,increasing,if_neg e,LabelledGame.score,flipPay]

theorem switchLeft {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (p : Script A) (q : Script B) (a : ℕ) :
    PairTurn f P true p q a ↔ PairTurn f (flipPay P) false q p a := by
  change ((increasing (p.interleave q) a).score P).outcome f true ↔ _
  rw [scoreReversal]
  rfl

theorem switchRight {A B : Type} (f : ℕ → ℕ) (P : Option (A × B × Bool) → Prop)
    (p : Script A) (q : Script B) (a : ℕ) :
    PairTurn f P false p q a ↔ PairTurn f (flipPay P) true q p a := by
  simpa only [flipTwice] using (switchLeft f (flipPay P) q p a).symm

/-- The shared source is now left-active in its two incident games,
after both neighbors have handed off. Their decorations can differ
across the third pair, provided their genuine unary transfers hold. -/
theorem closeAfterLeftPlain {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × B × Bool) → Prop) (Q : Option (A × C × Bool) → Prop)
    (R : Option (B × C × Bool) → Prop) (bp : ¬P none) (bq : ¬Q none) (br : ¬R none)
    (x : Script A) (hx : Plain x) (y y' : Script B) (z z' : Script C)
    (ty : Transfers f y y') (tz : Transfers f z z') (active : Bool) (a b c floor : ℕ)
    (ab : PairTurn f P true x y a) (ac : PairTurn f Q true x z b) (bc : PairTurn f R active y' z' c) :
    ∃ u v w side, P (some (u,v,false)) ∧ Q (some (u,w,false)) ∧ R (some (v,w,side)) := by
  obtain ⟨v,w,u,side,good,pq,qr⟩ := closeAfterRightPlain f hf R (flipPay P) (flipPay Q)
    br bp bq y y' z z' x hx ty tz active c a b floor bc ((switchLeft f P x y a).mp ab) ((switchLeft f Q x z b).mp ac)
  exact ⟨u,v,w,side,pq,qr,good⟩
end W19TurnReversal
