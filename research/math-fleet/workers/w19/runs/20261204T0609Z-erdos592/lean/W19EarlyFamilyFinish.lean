/- SPDX-License-Identifier: Apache-2.0
Once C's recorded pair scripts are plain, forget history labels by existential
projection. Both copies of each physical vertex remain related by the real
cursor transfer even when the two projections have different unread headers.
-/
import W19FixedPairTurns
namespace W19EarlyFamilyFinish
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19RecordedChoice W19RememberedPlay
  W19GamePrediction W19PredictedHeader W19LateControlDigits W19LocalChoice W19PrefixLive
  W19GlobalTurns W19FamilyReduction W19LateBranchRules W19FixedPairTurns W19LateCursorStack
  W19FinishTransfer W19StackSeam

def projected (P : Pay V V) : Option (V×V×Bool) → Prop
  | none => False
  | some (x,y,b) => ∃ l r, P (some ((l,x),(r,y),b))

theorem forgetCounts {A : Type} (p : Script A) (past : List ℕ) :
    sMap Prod.snd (markCounts p past)=p := by
  induction p generalizing past with
  | done => rfl
  | builder t ih => exact congrArg Script.builder (funext fun n => ih n _)
  | architect t ih => exact congrArg Script.architect (funext fun n => ih n _)
  | cut t ih => exact congrArg Script.cut (ih _)

theorem projectWin {f : ℕ → ℕ} (P : Pay V V) (bad : ¬ P none)
    (p q : Script V) (l r : List ℕ) (b : Bool) (floor : ℕ)
    (h : PairTurn f P b (markCounts p l) (markCounts q r) floor) :
    PairTurn f (projected P) b p q floor := by
  have weak : PairTurn f ((projected P) ∘ bothMap Prod.snd Prod.snd) b
      (markCounts p l) (markCounts q r) floor := by
    refine LabelledGame.outcomeTrue_mono _ ?_ f h
    intro z hz
    rcases z with _ | ⟨⟨lh,x⟩,⟨rh,y⟩,s⟩
    · exact (bad hz).elim
    · exact ⟨lh,rh,hz⟩
  have raw := (turnMap (markCounts p l) (markCounts q r) Prod.snd Prod.snd (projected P)
    f b floor).mp weak
  simpa only [forgetCounts] using raw

theorem finish {k} (g : Fixed k) (x y z : Opened) (ab : Bool)
    (empty : ∀ xs∈z.plans,xs=[]) (h : Holds g x.slot y.slot z.slot ab false false) :
    Triangle g.pay := by
  obtain ⟨i,j,o,s,h1,h2,h3⟩ := h
  have hp := projectWin g.pay g.bad (i.val.script false) (j.val.script false) _ _ ab s.ab h1
  have hq := projectWin g.pay g.bad (i.val.script true) (o.val.script false) _ _ false s.ac h2
  have hr := projectWin g.pay g.bad (j.val.script true) (o.val.script true) _ _ false s.bc h3
  have em : ∀ a∈pending o.val.stack,a=[] := by rw [o.property]; exact empty
  obtain ⟨ew,plain⟩ := exhausted o.val.stack em o.val.value
  change o.val.script false=o.val.script true at ew
  rw [← ew] at hr
  obtain ⟨u,v,w,side,⟨a,b,uv⟩,⟨c,d,uw⟩,⟨e,l,vw⟩⟩ :=
    closeAfterRightPlain g.f g.mono (projected g.pay) (projected g.pay) (projected g.pay)
      id id id (i.val.script true) (i.val.script false) (j.val.script true) (j.val.script false)
      (o.val.script false) plain (transfer i.val.stack _ _ _ _)
      (transfer j.val.stack _ _ _ _) ab s.ab s.ac s.bc 0 hp hq hr
  exact ⟨u,v,w,a,b,c,d,e,l,side,uv,uw,vw⟩

end W19EarlyFamilyFinish
