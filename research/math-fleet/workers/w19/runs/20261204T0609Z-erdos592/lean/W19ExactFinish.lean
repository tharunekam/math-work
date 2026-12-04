/- SPDX-License-Identifier: Apache-2.0
C termination for any fixed pair of complete Architect records in the
height-three root game. The AB cursor may retain pending marks.
-/
import W19ExactChoices
import W19EarlyFamilyFinish

namespace W19ExactFinish

open W19PlainFinish W19RecordedChoice W19GlobalTurns W19FamilyReduction
  W19LateCursorStack W19StackSeam W19FinishTransfer W19EarlyFamilyFinish
  W19ExactChoices W19ClockTraps

/-- The three physical positions carry the six actual residual scripts. -/
def Holds (g : Family) (x y z : Slot) (ab ac bc : Bool) : Prop :=
  ∃ (i : Carried x.layout) (j : Carried y.layout) (o : Carried z.layout) (s : Clocks),
    PairTurn g.f g.pay ab (markCounts (view i false) x.l) (markCounts (view j false) y.l) s.ab ∧
    PairTurn g.f g.pay ac (markCounts (view i true) x.r) (markCounts (view o false) z.l) s.ac ∧
    PairTurn g.f g.pay bc (markCounts (view j true) y.r) (markCounts (view o true) z.r) s.bc

/-- Both C turns are live when all physical C frames have exhausted their
marks. AB retains its current orientation and may continue after C finishes. -/
theorem finish (g : Family) (x y z : Opened) (ab : Bool)
    (empty : ∀ xs∈z.plans,xs=[]) (h : Holds g x.slot y.slot z.slot ab false false) :
    Triangle g.pay := by
  obtain ⟨i,j,o,s,h1,h2,h3⟩ := h
  have hp := projectWin g.pay g.bad (i.val.script false) (j.val.script false) _ _ ab s.ab h1
  have hq := projectWin g.pay g.bad (i.val.script true) (o.val.script false) _ _ false s.ac h2
  have hr := projectWin g.pay g.bad (j.val.script true) (o.val.script true) _ _ false s.bc h3
  have em : ∀ a∈pending o.val.stack,a=[] := by rw [o.property]; exact empty
  obtain ⟨agree,plain⟩ := exhausted o.val.stack em o.val.value
  change o.val.script false=o.val.script true at agree
  rw [← agree] at hr
  obtain ⟨u,v,w,side,⟨a,b,uv⟩,⟨c,d,uw⟩,⟨e,l,vw⟩⟩ :=
    closeAfterRightPlain g.f g.mono (projected g.pay) (projected g.pay) (projected g.pay)
      id id id (i.val.script true) (i.val.script false) (j.val.script true) (j.val.script false)
      (o.val.script false) plain (transfer i.val.stack _ _ _ _)
      (transfer j.val.stack _ _ _ _) ab s.ab s.ac s.bc 0 hp hq hr
  exact ⟨u,v,w,a,b,c,d,e,l,side,uv,uw,vw⟩

/-- The common left and right records can be retained explicitly on each
edge, although the AB closing orientation is chosen by its actual play. -/
theorem finishExact (g : Family) (x y z : Opened) (ab : Bool)
    (empty : ∀ xs∈z.plans,xs=[]) (h : Holds g x.slot y.slot z.slot ab false false) :
    ∃ a b c side,
      g.pay (some ((g.leftRecord,a),(g.rightRecord,b),side)) ∧
      g.pay (some ((g.leftRecord,a),(g.rightRecord,c),true)) ∧
      g.pay (some ((g.leftRecord,b),(g.rightRecord,c),true)) := by
  obtain ⟨a,b,c,l₁,r₁,l₂,r₂,l₃,r₃,s,h₁,h₂,h₃⟩ := finish g x y z ab empty h
  obtain ⟨e₁,e₂⟩ := g.supported _ _ _ _ _ h₁
  obtain ⟨e₃,e₄⟩ := g.supported _ _ _ _ _ h₂
  obtain ⟨e₅,e₆⟩ := g.supported _ _ _ _ _ h₃
  exact ⟨a,b,c,s,by simpa only [e₁,e₂] using h₁,by simpa only [e₃,e₄] using h₂,
    by simpa only [e₅,e₆] using h₃⟩

end W19ExactFinish
