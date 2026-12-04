/- SPDX-License-Identifier: Apache-2.0
Build the three post-opening balanced physical stacks from actual winning
root games while retaining all original graph-implying terminal payoffs.
-/
import W19CycleTransitions
import W19FirstFullRound
namespace W19BalancedRoots
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19CursorTransfer W19PlainWingFanning W19PositiveRightQuota W19NestedFirstCut
  W19ControlShape W19MarkedCuts W19LateCursorStack W19BalancedFrontier W19BalancedDescent W19CycleTransitions
private theorem bindDone {A : Type} (p : Script A) : p.bind done = p := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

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


private theorem opening {H : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (L R : Script (Value H) → ℕ → Prop) (bl : BuilderStep f L) (br : BuilderStep f R)
    (al : ArchitectStep L) (ar : ArchitectStep R) (a b floor : ℕ)
    (hl : L (sub H true) a) (hr : R (sub H true) b) :
    ∃ p : Port H, floor<p.value ∧ L (.cut (p.view false)) p.value ∧ R (.cut (p.view true)) p.value := by
  have l : L ((sub H true).bind (render (Stack.root : Stack H H) false)) a := by
    change L ((sub H true).bind done) a; rwa [bindDone]
  have r : R ((sub H true).bind (render (Stack.root : Stack H H) true)) b := by
    change R ((sub H true).bind done) b; rwa [bindDone]
  obtain ⟨k,t,good,gt,p,q⟩ := openBalanced f hf L R bl br al ar H Stack.root
    (by intro w h; cases h) a b floor l r
  exact ⟨⟨k,t,good⟩,gt,p,q⟩

theorem roots (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ) (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False) (P Q R : Pay (d+1))
    (ep : ∀ z, P z → edge E z) (eq : ∀ z, Q z → edge E z) (er : ∀ z, R z → edge E z)
    (a b c floor : ℕ) (ab : PairTurn f P true (root d) (root d) a)
    (ac : PairTurn f Q true (root d) (root d) b) (bc : PairTurn f R true (root d) (root d) c) :
    ∃ x y z : Port (d+1), floor<x.value ∧ x.value<y.value ∧ y.value<z.value ∧
      Wins f P Q R ⟨.a,x,y,z,y.value,z.value,z.value⟩ := by
  have bp : ¬ P none := ep none
  have bq : ¬ Q none := eq none
  have br : ¬ R none := er none
  have ewin : ∃ a, PairTurn f (edge E) true (root d) (root d) a := ⟨c,mono f er bc⟩
  obtain ⟨x,tx,pab,pac⟩ := opening f hf
    (fun s => PairTurn f P true s (root d)) (fun s => PairTurn f Q true s (root d))
    (leftTurnBuilder f P bp _) (leftTurnBuilder f Q bq _) (fun _ _ h => h) (fun _ _ h => h)
    a b floor (leftPos f hf d E nt P ep a ab) (leftPos f hf d E nt Q eq b ac)
  obtain ⟨y,ty,qab,qbc⟩ := opening f hf (PairTurn f P false (x.view false))
    (fun s => PairTurn f R true s (root d)) (rightTurnBuilder f P bp _)
    (leftTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h) x.value c x.value
    (rightPos f hf d E nt ewin P ep _ (transfer x.stack f false false _) _ pab)
    (leftPos f hf d E nt R er c bc)
  obtain ⟨z,tz,rac,rbc⟩ := opening f hf (PairTurn f Q false (x.view true))
    (PairTurn f R false (y.view true)) (rightTurnBuilder f Q bq _) (rightTurnBuilder f R br _)
    (fun _ _ h => h) (fun _ _ h => h) x.value y.value y.value
    (rightPos f hf d E nt ewin Q eq _ (transfer x.stack f true true _) _ pac)
    (rightPos f hf d E nt ewin R er _ (transfer y.stack f true true _) _ qbc)
  exact ⟨x,y,z,tx,ty,tz,qab,rac,rbc⟩
end W19BalancedRoots
