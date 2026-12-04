/- SPDX-License-Identifier: Apache-2.0
An actual-game common neighbor from two unmarked right handoffs. The
third edge is an arbitrary winning pair on full roots, not a compatible
static schedule. No bound on its cuts or its future choices occurs.
-/
import W19DormantTransfer
import W19ControlShape
namespace W19PlainWingFanning
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19ScriptHeader W19DormantTransfer

private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done x => rfl
  | cut t ih => exact congrArg cut ih
  | architect t ih => exact congrArg architect (funext ih)
  | builder t ih => exact congrArg builder (funext ih)

/-- Root count zero and every positive root count have identical unary
value quantifiers. In particular a completely unrestricted root Keep
can be obtained from an unmarked root Force predicate. -/
theorem unmarkedToRoot (f : ℕ → ℕ) (d : ℕ) : Transfers f (sub (d+1) false) (W19ControlShape.root d) := by
  intro U h
  have h0 := subTransfer f (d+1) false false U h
  have hp := subTransfer f (d+1) false true U h
  intro n
  cases n with
  | zero => exact h0
  | succ n => exact hp n

private def unitProperty {A : Type} (U : A → Prop) : Option (A × Unit × Bool) → Prop
  | none => False
  | some (x,_,_) => U x

private theorem plainFinishWin {A : Type} (f : ℕ → ℕ) (hf : StrictMono f) (U : A → Prop)
    (p : Script A) (hp : Plain p) (u : Force f U p) (n : ℕ) :
    PairTurn f (unitProperty U) false p (.done ()) n := by
  induction p generalizing n with
  | done x => exact u
  | architect | cut => exact hp.elim
  | builder t ih =>
    have high : ∀ᶠ i in atTop, n < f i := (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
    change ∀ᶠ i in atTop, ((if n < f i then increasing ((t (f i)).finish (fun x => some (x,(),true)) none) (f i)
      else LabelledGame.terminal none).score (unitProperty U)).outcome f true
    filter_upwards [u,high] with i hi hn
    rw [if_pos hn]
    exact ih _ (hp _) hi _

/-- Retain two arbitrary unary properties in one genuine winning primary
pair. They are forced on plain endpoint scripts and transfer to the
actual endpoint decorations. This uses the verified three-way closure
with a terminal unit as the third endpoint, avoiding any joint-profile
assumption. -/
theorem primaryWithRestrictions {A B : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (R : Option (A × B × Bool) → Prop) (badR : ¬R none)
    (U : A → Prop) (V : B → Prop) (p p' : Script A) (q q' : Script B)
    (hp : Plain p) (hq : Plain q) (up : Force f U p) (vq : Force f V q)
    (tp : Transfers f p p') (tq : Transfers f q q') (active : Bool) (floor : ℕ)
    (primary : PairTurn f R active p' q' floor) :
    ∃ a b side, R (some (a,b,side)) ∧ U a ∧ V b := by
  obtain ⟨a,b,_,side,win,hu,hv⟩ := closeAfterRightPlain f hf R (unitProperty U) (unitProperty V) badR
    (fun h => h) (fun h => h) p p' q q' (.done ()) trivial tp tq active floor 0 0 0
    primary (plainFinishWin f hf U p hp up 0) (plainFinishWin f hf V q hq vq 0)
  exact ⟨a,b,side,win,hu,hv⟩

private theorem wingForce {A B : Type} (f : ℕ → ℕ) (hf : StrictMono f) (P : Option (A × B × Bool) → Prop)
    (x : Script A) (y : Script B) (hy : Plain y) (n : ℕ) (wing : PairTurn f P false x y n) :
    Force f (fun v => ∀ m, finishAgainst f P v x m) y := by
  have h : Live f P (rightView x) (y.bind done) n := by rw [bindDone]; exact wing
  exact plainPrefixForce f hf P (rightView x) y hy done n h

/-- Two wins with a shared plain residual and a fully unmarked right
root suffice to close a triangle against an unrelated, unrestricted
root/root winning pair. All three terminal witnesses are common. -/
theorem commonNeighbor {A : Type} (f : ℕ → ℕ) (hf : StrictMono f) (d e : ℕ)
    (x : Script A) (plain : Plain x)
    (P : Option (A × Value (d+1) × Bool) → Prop) (Q : Option (A × Value (e+1) × Bool) → Prop)
    (R : Option (Value (d+1) × Value (e+1) × Bool) → Prop)
    (badP : ¬P none) (badQ : ¬Q none) (badR : ¬R none)
    (a b c : ℕ) (active : Bool)
    (ab : PairTurn f P false x (sub (d+1) false) a) (ac : PairTurn f Q false x (sub (e+1) false) b)
    (bc : PairTurn f R active (W19ControlShape.root d) (W19ControlShape.root e) c) :
    ∃ u v w side, P (some (u,v,true)) ∧ Q (some (u,w,true)) ∧ R (some (v,w,side)) := by
  let U := fun v => ∀ n, finishAgainst f P v x n
  let V := fun w => ∀ n, finishAgainst f Q w x n
  have pd := W19MarkedCuts.subFalsePlain (d+1)
  have pe := W19MarkedCuts.subFalsePlain (e+1)
  obtain ⟨v,w,side,good,uv,vw⟩ := primaryWithRestrictions f hf R badR U V
    _ _ _ _ pd pe (wingForce f hf P x _ pd a ab) (wingForce f hf Q x _ pe b ac)
    (unmarkedToRoot f d) (unmarkedToRoot f e) active c bc
  obtain ⟨u,last,_,pv,qw⟩ := readCommonPlain f hf x plain (finishAgainst f P v) (finishAgainst f Q w)
    (finishBuilder f P badP v) (finishBuilder f Q badQ w) 0 0 0 (uv 0) (vw 0)
  exact ⟨u,v,w,side,pv,qw,good⟩

def edge {X : Type} (E : X → X → Prop) : Option (X × X × Bool) → Prop
  | none => False
  | some (x,y,_) => E x y

/-- A triangle-free ordinal graph with a full-root pair win cannot
have this real residual handoff, even after further thinning. One
occurrence of the wing is enough; it is used at both incident edges. -/
theorem noUnmarkedWing (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (noTri : ∀ x y z, E x y → E x z → E y z → False)
    (floor : ℕ) (active : Bool)
    (rootWin : PairTurn f (edge E) active (W19ControlShape.root d) (W19ControlShape.root d) floor)
    (x : Script (Value (d+1))) (plain : Plain x) (a : ℕ) :
    ¬ PairTurn f (edge E) false x (sub (d+1) false) a := by
  intro wing
  obtain ⟨u,v,w,_,ab,ac,bc⟩ := commonNeighbor f hf d d x plain (edge E) (edge E) (edge E)
    (fun h => h) (fun h => h) (fun h => h) a a floor active wing wing rootWin
  exact noTri u v w ab ac bc
end W19PlainWingFanning
