/- SPDX-License-Identifier: Apache-2.0
Only well-formed increasing pair traces need to satisfy a finite record cover.
The witness retains the two actual root reads, their weave through the game,
both physical endpoints and the original terminal direction.
-/
import W19UniformAvoidance
namespace W19ActualTraceCover
open W19PlainFinish W19ControlShape W19MarkedCuts W19RecordedChoice W19WeaveTokens W19ShapeCodec
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19CertifiedCover W19FiniteAvoidance

structure Trace (floor : ℕ) where
  x : V
  y : V
  side : Bool
  leftEvents : List Event
  rightEvents : List Event
  allEvents : List Event
  leftRead : Reads (root 2) leftEvents x
  rightRead : Reads (root 2) rightEvents y
  woven : Weave true leftEvents rightEvents allEvents side
  sorted : (floor::allEvents.filterMap Event.number).Pairwise (·<·)

def Trace.label {floor : ℕ} (t : Trace floor) : Result :=
  some ((t.leftEvents.filterMap countEvent,t.x),(t.rightEvents.filterMap countEvent,t.y),t.side)

theorem witness (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (floor : ℕ)
    (win : RootWin f P floor) : ∃ t : Trace floor,P t.label := by
  let p := markCounts (root 2) []
  obtain ⟨⟨ls,x⟩,⟨rs,y⟩,s,l,r,w,ok,hl,hr,hw,hi⟩ := completePairPosition f P bad p p floor win
  obtain ⟨xl,el⟩ := readCountHistory (root 2) [] hl
  obtain ⟨yr,er⟩ := readCountHistory (root 2) [] hr
  change ls=l.filterMap countEvent at el
  change rs=r.filterMap countEvent at er
  subst ls rs
  exact ⟨⟨x,y,s,l,r,w,xl,yr,hw,hi⟩,ok⟩

theorem outside (es : List Entry) (checked : es.all Checks=true) (P : Pay V V)
    (bad : ¬P none) (noTriangle : ¬Triangle P) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor) :
    ∃ t : Trace floor, P t.label ∧ ∀ e∈es,¬Covers e t.label := by
  obtain ⟨h,_,hw⟩ := avoid es checked P bad noTriangle f hf floor win
  exact witness (Outside es P) (fun h => bad h.1) (f∘h) floor hw

theorem triangle (es : List Entry) (checked : es.all Checks=true) (P : Pay V V)
    (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor)
    (covered : ∀ t : Trace floor,P t.label → ∃ e∈es,Covers e t.label) : Triangle P := by
  by_contra noTriangle
  obtain ⟨t,ok,miss⟩ := outside es checked P bad noTriangle f hf floor win
  obtain ⟨e,he,hit⟩ := covered t ok
  exact miss e he hit

end W19ActualTraceCover
