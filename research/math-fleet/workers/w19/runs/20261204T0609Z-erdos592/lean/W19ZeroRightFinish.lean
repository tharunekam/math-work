/- SPDX-License-Identifier: Apache-2.0
Inside direction with one left cut and no right cuts. Two physical guarded
events suffice. C then chooses the real zero header in both right games.
-/
import W19ActualCutBalance
import W19ExactWord
namespace W19ZeroRightFinish
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19RecordedChoice W19ControlShape
  W19PredictedHeader W19GlobalTurns W19FamilyReduction W19ExactChoices W19ExactFinish
  W19ExactEmissions W19ExactBoard W19ExactWord W19LateCursorStack W19EarlyFamilyFinish
  W19FinishTransfer

/-- C is still at its root when both incident games turn right. A zero
right record forces the very same plain, unbounded physical script in both. -/
theorem unopened (g : Family) (zero : g.rightRecord=[0]) (x y : Opened) (ab : Bool)
    (h : Holds g x.slot y.slot initial ab false false) : Triangle g.pay := by
  obtain ⟨i,j,_,s,hp,hq,hr⟩ := h
  have valid : Matches g.rightRecord [] 0=true := by rw [zero]; rfl
  have q := (right g (i.val.script true) x.r).choose [] 0 valid
    (fun n => node n (sub 2)) s.ac hq
  have r := (right g (j.val.script true) y.r).choose [] 0 valid
    (fun n => node n (sub 2)) s.bc hr
  let z : W19PlainFinish.Script V := node 0 (sub 2)
  have aq := projectWin g.pay g.bad (i.val.script true) z _ [0] false s.ac q
  have br := projectWin g.pay g.bad (j.val.script true) z _ [0] false s.bc r
  have ap := projectWin g.pay g.bad (i.val.script false) (j.val.script false) _ _ ab s.ab hp
  obtain ⟨a,b,c,side,⟨l₁,r₁,hab⟩,⟨l₂,r₂,hac⟩,⟨l₃,r₃,hbc⟩⟩ :=
    closeAfterRightPlain g.f g.mono (projected g.pay) (projected g.pay) (projected g.pay)
      id id id (i.val.script true) (i.val.script false) (j.val.script true) (j.val.script false)
      z (subFalsePlain 3) (transfer i.val.stack _ _ _ _) (transfer j.val.stack _ _ _ _)
      ab s.ab s.ac s.bc 0 ap aq br
  exact ⟨a,b,c,l₁,r₁,l₂,r₂,l₃,r₃,side,hab,hac,hbc⟩

def pairWord : List W19ExactBoard.Event :=
  [⟨.a,.both,.fresh .both [] (.down .both [] (.down .both [] .stay))⟩,
   ⟨.b,.second,.fresh .second [] (.down .second [] (.down .second [] .stay))⟩]

def afterPair : Board :=
  ⟨some ⟨[[],[],[]],[1,0,0],[1,0,0]⟩,some ⟨[[],[],[]],[0],[1,0,0]⟩,none,⟨1,1,1⟩⟩

theorem two_events : run [1,0,0] [0] start pairWord=some afterPair := rfl

theorem singleton (g : Family) (hl : g.leftRecord=[1,0,0]) (hr : g.rightRecord=[0])
    (floor : ℕ) (win : RootWin g.f g.pay floor) : Triangle g.pay := by
  have h := run_sound g pairWord start afterPair (by simpa only [hl,hr] using two_events)
    (start_sound g floor win)
  exact unopened g hr _ _ false h

end W19ZeroRightFinish
