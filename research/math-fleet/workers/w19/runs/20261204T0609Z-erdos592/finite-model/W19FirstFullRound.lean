/- SPDX-License-Identifier: Apache-2.0
First complete A/B/C common-cut round in a genuine finite-height
triangle-free graph game. The three pair payoffs may be distinct and
retain all of their earlier finite promises and side conditions.
No completed common endpoints or second round is inferred.
-/
import W19NestedFirstCut
import W19PositiveRightQuota
namespace W19FirstFullRound
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19PlainWingFanning W19PositiveRightQuota W19NestedFirstCut W19ControlShape

private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

private theorem aligned (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (L R : Script (Value d) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (sub d true) a) (hr : R (sub d true) b) :
    ∃ (t : Bool → Script (Value d)) (last : ℕ), floor < last ∧
      (∀ i j, Transfers f (t i) (t j)) ∧ L (.cut (t false)) last ∧ R (.cut (t true)) last := by
  obtain ⟨t,last,gt,tr,hp,hq⟩ := firstJointCut f hf L R bl br al ar d done done a b floor
    (by rwa [bindDone]) (by rwa [bindDone])
  rw [bindDone] at hp hq
  exact ⟨t,last,gt,tr,hp,hq⟩

private theorem mono {A B : Type} (f : ℕ → ℕ) {P Q : Option (A × B × Bool) → Prop}
    (map : ∀ z, P z → Q z) {i p q a} (h : PairTurn f P i p q a) : PairTurn f Q i p q a :=
  LabelledGame.outcomeTrue_mono _ map f h

private theorem leftPos (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (P : Option (Value (d+1) × Value (d+1) × Bool) → Prop) (ep : ∀ z, P z → edge E z)
    (a : ℕ) (h : PairTurn f P true (root d) (root d) a) :
    PairTurn f P true (sub (d+1) true) (root d) a := by
  have nz := (positiveOpening f hf d E nt a (mono f ep h)).1
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (nz (mono f ep hn)).elim
  | succ n => exact ⟨n,hn⟩

private theorem rightPos (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (Ewin : ∃ a, PairTurn f (edge E) true (root d) (root d) a)
    (P : Option (Value (d+1) × Value (d+1) × Bool) → Prop) (ep : ∀ z, P z → edge E z)
    (p : Script (Value (d+1))) (tp : Transfers f p p) (a : ℕ)
    (h : PairTurn f P false p (root d) a) : PairTurn f P false p (sub (d+1) true) a := by
  obtain ⟨c,hc⟩ := Ewin
  have nz := (positiveQuotaAtCut f hf d E nt c true hc p tp a (mono f ep h)).1
  obtain ⟨n,hn⟩ := h
  cases n with
  | zero => exact (nz (mono f ep hn)).elim
  | succ n => exact ⟨n,hn⟩

/-- The same B/C opening can be used after any genuine right handoffs at
A. The two earlier A scripts need not coincide, and only their individual
self-transfers are needed to choose positive next quotas. -/
theorem fromFirstCut (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (P Q R : Option (Value (d+1) × Value (d+1) × Bool) → Prop)
    (ep : ∀ z, P z → edge E z) (eq : ∀ z, Q z → edge E z) (er : ∀ z, R z → edge E z)
    (x x' : Script (Value (d+1))) (tx : Transfers f x x) (tx' : Transfers f x' x')
    (ta c : ℕ) (pab : PairTurn f P false x (root d) ta)
    (pac : PairTurn f Q false x' (root d) ta) (bc : PairTurn f R true (root d) (root d) c) :
    ∃ (y z : Bool → Script (Value (d+1))) (tb tc : ℕ), ta < tb ∧ tb < tc ∧
      (∀ i j, Transfers f (y i) (y j)) ∧ (∀ i j, Transfers f (z i) (z j)) ∧
      PairTurn f P true x (y false) tb ∧ PairTurn f Q true x' (z false) tc ∧
      PairTurn f R true (y true) (z true) tc := by
  have bp : ¬P none := ep none
  have bq : ¬Q none := eq none
  have br : ¬R none := er none
  have ewin : ∃ a, PairTurn f (edge E) true (root d) (root d) a := ⟨c,mono f er bc⟩
  obtain ⟨y,tb,htb,ty,qab,qbc⟩ := aligned f hf (d+1)
    (PairTurn f P false x) (fun p => PairTurn f R true p (root d))
    (rightTurnBuilder f P bp _) (leftTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h) ta c ta
    (rightPos f hf d E nt ewin P ep _ tx ta pab) (leftPos f hf d E nt R er c bc)
  obtain ⟨z,tc,htc,tz,rac,rbc⟩ := aligned f hf (d+1)
    (PairTurn f Q false x') (PairTurn f R false (y true))
    (rightTurnBuilder f Q bq _) (rightTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h) ta tb tb
    (rightPos f hf d E nt ewin Q eq _ tx' ta pac)
    (rightPos f hf d E nt ewin R er _ (ty true true) tb qbc)
  exact ⟨y,z,tb,tc,htb,htc,ty,tz,qab,rac,rbc⟩

/-- Applies to any three real root wins on the same f whose payoffs
imply edges of one triangle-free graph. A opens against the two pristine
right roots, B jointly as AB-right and BC-left, then C as both right
owners. After these three strictly successive common physical leaf
events, AB, AC and BC all have genuine left-turn wins. -/
theorem firstFullRound (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (P Q R : Option (Value (d+1) × Value (d+1) × Bool) → Prop)
    (ep : ∀ z, P z → edge E z) (eq : ∀ z, Q z → edge E z) (er : ∀ z, R z → edge E z)
    (a b c floor : ℕ) (ab : PairTurn f P true (root d) (root d) a)
    (ac : PairTurn f Q true (root d) (root d) b) (bc : PairTurn f R true (root d) (root d) c) :
    ∃ (x y z : Bool → Script (Value (d+1))) (ta tb tc : ℕ),
      floor < ta ∧ ta < tb ∧ tb < tc ∧
      (∀ i j, Transfers f (x i) (x j)) ∧ (∀ i j, Transfers f (y i) (y j)) ∧
      (∀ i j, Transfers f (z i) (z j)) ∧
      PairTurn f P true (x false) (y false) tb ∧ PairTurn f Q true (x true) (z false) tc ∧
      PairTurn f R true (y true) (z true) tc := by
  have bp : ¬P none := ep none
  have bq : ¬Q none := eq none
  obtain ⟨x,ta,hta,tx,pab,pac⟩ := aligned f hf (d+1)
    (fun p => PairTurn f P true p (root d)) (fun p => PairTurn f Q true p (root d))
    (leftTurnBuilder f P bp _) (leftTurnBuilder f Q bq _) (fun _ _ h => h) (fun _ _ h => h) a b floor
    (leftPos f hf d E nt P ep a ab) (leftPos f hf d E nt Q eq b ac)
  obtain ⟨y,z,tb,tc,htb,htc,ty,tz,qab,rac,rbc⟩ := fromFirstCut f hf d E nt P Q R ep eq er
    _ _ (tx false false) (tx true true) ta c pab pac bc
  exact ⟨x,y,z,ta,tb,tc,hta,htb,htc,tx,ty,tz,qab,rac,rbc⟩
end W19FirstFullRound
