/- SPDX-License-Identifier: Apache-2.0
A physical vertex can be read whenever both incident games give it the
turn. A shared leaf can switch just one of those games or both. Preserve
the untouched pair, all terminal conditions and all chronological clocks.
-/
import W19ExclusiveDescent
import W19CycleTransitions
namespace W19TournamentGame
open W19PlainFinish W19PlainFinish.Script W19PlainWingFanning W19CursorTransfer W19PredictedHeader
  W19LateCursorStack W19BalancedDescent W19ExclusiveOpening W19ExclusiveDescent W19TurnReversal
open W19CycleTransitions (Pay)

inductive Owner where | a | b | c
structure Board (H : ℕ) where
  x : Port H
  y : Port H
  z : Port H
  a : ℕ
  b : ℕ
  c : ℕ
  abLeft : Bool
  acLeft : Bool
  bcLeft : Bool

def boardClock {H} (s : Board H) := max s.a (max s.b s.c)
def seat {H} (s : Board H) : Owner → Port H
  | .a => s.x | .b => s.y | .c => s.z

def source {H} (s : Board H) : Owner → Prop
  | .a => s.abLeft=true ∧ s.acLeft=true
  | .b => s.abLeft=false ∧ s.bcLeft=true
  | .c => s.acLeft=false ∧ s.bcLeft=false

def update {H} (s : Board H) (r : HeaderReader) (u : Port H) : Owner → Board H
  | .a => ⟨u,s.y,s.z,u.value,u.value,s.c,!(r.reads false),!(r.reads true),s.bcLeft⟩
  | .b => ⟨s.x,u,s.z,u.value,s.b,u.value,r.reads false,s.acLeft,!(r.reads true)⟩
  | .c => ⟨s.x,s.y,u,s.a,u.value,u.value,s.abLeft,r.reads false,r.reads true⟩

def win {H} (f : ℕ → ℕ) (P Q R : Pay H) (s : Board H) : Prop :=
  PairTurn f P s.abLeft (s.x.view false) (s.y.view false) s.a ∧
  PairTurn f Q s.acLeft (s.x.view true) (s.z.view false) s.b ∧
  PairTurn f R s.bcLeft (s.y.view true) (s.z.view true) s.c

def Accepted {H} (P Q R : Pay H) := ∃ x y z i j k, P (some (x,y,i)) ∧ Q (some (x,z,j)) ∧ R (some (y,z,k))

theorem atSource {H} (f : ℕ → ℕ) (hf : StrictMono f) (P Q R : Pay H)
    (bp : ¬P none) (bq : ¬Q none) (br : ¬R none) (s : Board H) (w : win f P Q R s)
    (o : Owner) (ho : source s o) : Accepted P Q R ∨
    ∃ (r : HeaderReader) (u : Port H), boardClock s<u.value ∧ PartialHandoff (seat s o) u r ∧
      win f P Q R (update s r u o) := by
  obtain ⟨x,y,z,a,b,c,i,j,k⟩ := s
  obtain ⟨ab,ac,bc⟩ := w
  cases o with
  | a =>
    obtain ⟨rfl,rfl⟩ := ho
    rcases advanceOrDone x f hf (fun v => PairTurn f P true v (y.view false))
      (fun v => PairTurn f Q true v (z.view false)) (leftTurnBuilder f P bp _) (leftTurnBuilder f Q bq _)
      (fun _ _ h => h) (fun _ _ h => h) a b (max a (max b c)) ab ac with ⟨e,pl⟩|⟨r,u,gt,tr,p,q⟩
    · obtain ⟨x',y',z',k',p,q,r⟩ := closeAfterLeftPlain f hf P Q R bp bq br _ pl _ _ _ _
        (W19LateCursorStack.transfer y.stack f false true _) (W19LateCursorStack.transfer z.stack f false true _)
        k a b c c ab (e ▸ ac) bc
      exact Or.inl ⟨x',y',z',false,false,k',p,q,r⟩
    · exact Or.inr ⟨r,u,gt,tr,by cases r <;> exact ⟨p,q,bc⟩⟩
  | b =>
    obtain ⟨rfl,rfl⟩ := ho
    rcases advanceOrDone y f hf (PairTurn f P false (x.view false))
      (fun v => PairTurn f R true v (z.view true)) (rightTurnBuilder f P bp _) (leftTurnBuilder f R br _)
      (fun _ _ h => h) (fun _ _ h => h) a c (max a (max b c)) ab bc with ⟨e,pl⟩|⟨r,u,gt,tr,p,rr⟩
    · obtain ⟨y',x',z',j',p,r,q⟩ := closeAfterLeftPlain f hf (flipPay P) R Q bp br bq _ pl _ _ _ _
        (W19LateCursorStack.transfer x.stack f false true _) (W19LateCursorStack.transfer z.stack f true false _)
        j a c b c ((switchRight f P _ _ _).mp ab) (e ▸ bc) ac
      exact Or.inl ⟨x',y',z',true,j',false,p,q,r⟩
    · exact Or.inr ⟨r,u,gt,tr,by cases r <;> exact ⟨p,ac,rr⟩⟩
  | c =>
    obtain ⟨rfl,rfl⟩ := ho
    rcases advanceOrDone z f hf (PairTurn f Q false (x.view true)) (PairTurn f R false (y.view true))
      (rightTurnBuilder f Q bq _) (rightTurnBuilder f R br _)
      (fun _ _ h => h) (fun _ _ h => h) b c (max a (max b c)) ac bc with ⟨e,pl⟩|⟨r,u,gt,tr,q,rr⟩
    · obtain ⟨z',x',y',i',q,r,p⟩ := closeAfterLeftPlain f hf (flipPay Q) (flipPay R) P bq br bp _ pl _ _ _ _
        (W19LateCursorStack.transfer x.stack f true false _) (W19LateCursorStack.transfer y.stack f true false _)
        i b c a c ((switchRight f Q _ _ _).mp ac) (e ▸ (switchRight f R _ _ _).mp bc) ab
      exact Or.inl ⟨x',y',z',i',true,true,p,q,r⟩
    · exact Or.inr ⟨r,u,gt,tr,by cases r <;> exact ⟨ab,q,rr⟩⟩
end W19TournamentGame
