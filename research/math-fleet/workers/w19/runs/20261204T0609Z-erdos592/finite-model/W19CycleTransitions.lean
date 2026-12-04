/- SPDX-License-Identifier: Apache-2.0
Actual cyclic handoffs A,B,C on three winning scored games. Each paired
source is advanced by the same physical move above every previous clock.
Joint exhaustion at any of the three source positions gives a triangle.
-/
import W19BalancedDescent
import W19TurnReversal
namespace W19CycleTransitions
open W19PlainFinish W19PlainFinish.Script W19PlainWingFanning W19NestedFirstCut
  W19CursorTransfer W19LateCursorStack W19BalancedDescent W19TurnReversal W19FinishTransfer

inductive Phase where | a | b | c
structure State (H : ℕ) where
  phase : Phase
  x : Port H
  y : Port H
  z : Port H
  ab : ℕ
  ac : ℕ
  bc : ℕ

def active {H} (s : State H) : Port H :=
  match s.phase with | .a => s.x | .b => s.y | .c => s.z

def step {H} (s : State H) (u : Port H) : State H :=
  match s.phase with
  | .a => ⟨.b,u,s.y,s.z,u.value,u.value,s.bc⟩
  | .b => ⟨.c,s.x,u,s.z,u.value,s.ac,u.value⟩
  | .c => ⟨.a,s.x,s.y,u,s.ab,u.value,u.value⟩

def clock {H} (s : State H) : ℕ := max s.ab (max s.ac s.bc)

def Move {H} (s t : State H) : Prop :=
  ∃ u, clock s<u.value ∧ Handoff (active s) u ∧ t=step s u

abbrev Pay (H : ℕ) := Option (Value H × Value H × Bool) → Prop
def Wins {H} (f : ℕ → ℕ) (P Q R : Pay H) (s : State H) : Prop :=
  let (l,m,n) := match s.phase with
    | .a => (true,true,true)
    | .b => (false,false,true)
    | .c => (true,false,false)
  PairTurn f P l (s.x.view false) (s.y.view false) s.ab ∧
  PairTurn f Q m (s.x.view true) (s.z.view false) s.ac ∧
  PairTurn f R n (s.y.view true) (s.z.view true) s.bc

theorem continuing {H} (f : ℕ → ℕ) (hf : StrictMono f) (P Q R : Pay H)
    (bp : ¬P none) (bq : ¬Q none) (br : ¬R none)
    (s : State H) (hs : Wins f P Q R s) (j : ℕ)
    (hl : (active s).depth false=some j) (hr : (active s).depth true=some j) :
    ∃ u : Port H, clock s<u.value ∧ Handoff (active s) u ∧ Wins f P Q R (step s u) := by
  obtain ⟨ph,x,y,z,a,b,c⟩ := s
  cases ph with
  | a =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨p,gt,tr,hp,hq⟩ := advance x f hf j hl hr
      (fun v => PairTurn f P true v (y.view false)) (fun v => PairTurn f Q true v (z.view false))
      (leftTurnBuilder f P bp _) (leftTurnBuilder f Q bq _) (fun _ _ h => h) (fun _ _ h => h)
      a b (max a (max b c)) ab ac
    exact ⟨p,gt,tr,hp,hq,bc⟩
  | b =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨p,gt,tr,hp,hr⟩ := advance y f hf j hl hr
      (PairTurn f P false (x.view false)) (fun v => PairTurn f R true v (z.view true))
      (rightTurnBuilder f P bp _) (leftTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h)
      a c (max a (max b c)) ab bc
    exact ⟨p,gt,tr,hp,ac,hr⟩
  | c =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨p,gt,tr,hq,hr⟩ := advance z f hf j hl hr
      (PairTurn f Q false (x.view true)) (PairTurn f R false (y.view true))
      (rightTurnBuilder f Q bq _) (rightTurnBuilder f R br _) (fun _ _ h => h) (fun _ _ h => h)
      b c (max a (max b c)) ac bc
    exact ⟨p,gt,tr,ab,hq,hr⟩

theorem exhaustion {H} (f : ℕ → ℕ) (hf : StrictMono f) (P Q R : Pay H)
    (bp : ¬P none) (bq : ¬Q none) (br : ¬R none)
    (s : State H) (hs : Wins f P Q R s) (hl : (active s).depth false=none)
    (hr : (active s).depth true=none) :
    ∃ x y z i j k, P (some (x,y,i)) ∧ Q (some (x,z,j)) ∧ R (some (y,z,k)) := by
  obtain ⟨ph,x,y,z,a,b,c⟩ := s
  cases ph with
  | a =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨e,h⟩ := finished x hl hr
    obtain ⟨u,v,w,k,p,q,r⟩ := closeAfterLeftPlain f hf P Q R bp bq br _ h _ _ _ _
      (transfer y.stack f false true _) (transfer z.stack f false true _) true a b c c ab (e ▸ ac) bc
    exact ⟨u,v,w,false,false,k,p,q,r⟩
  | b =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨e,h⟩ := finished y hl hr
    obtain ⟨v,u,w,j,p,r,q⟩ := closeAfterLeftPlain f hf (flipPay P) R Q bp br bq _ h _ _ _ _
      (transfer x.stack f false true _) (transfer z.stack f true false _) false a c b c
      ((switchRight f P _ _ _).mp ab) (e ▸ bc) ac
    exact ⟨u,v,w,true,j,false,p,q,r⟩
  | c =>
    obtain ⟨ab,ac,bc⟩ := hs
    obtain ⟨e,h⟩ := finished z hl hr
    obtain ⟨w,u,v,i,q,r,p⟩ := closeAfterLeftPlain f hf (flipPay Q) (flipPay R) P bq br bp _ h _ _ _ _
      (transfer x.stack f true false _) (transfer y.stack f true false _) true b c a c
      ((switchRight f Q _ _ _).mp ac) (e ▸ ((switchRight f R _ _ _).mp bc)) ab
    exact ⟨u,v,w,i,true,true,p,q,r⟩

end W19CycleTransitions
