/- SPDX-License-Identifier: Apache-2.0
Thin the actual inside game past all 2,461 small physical record pairs.
-/
import W19FiveCutLookup
import W19InsideCover
namespace W19InsideSixCuts
open W19PlainFinish W19CursorTransfer W19ControlShape W19RecordedChoice W19GamePrediction
  W19GlobalTurns W19LateBranchRules W19FamilyReduction W19CertifiedCover W19ActualTraceCover
  W19SmallTableLookup W19InsideCover

def small (z : Result) : Prop := zeroPair z ∨ ∃ e ∈ W19FiveCutLookup.entries, Covers e z

theorem small_of_trace {floor : ℕ} (t : Trace floor) (side : t.side=true)
    (high : t.leftEvents.count .cut≤5) : small t.label := by
  have bal := W19ActualCutBalance.inside t side
  by_cases hz : t.rightEvents.count .cut=0
  · exact Or.inl (W19ActualCutBalance.insideZero t side hz)
  · exact Or.inr (W19FiveCutLookup.covered t side (by omega) high)

theorem triangle (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor)
    (smallTraces : ∀ t : Trace floor,P t.label → t.side=true ∧ t.leftEvents.count .cut≤5) :
    Triangle P := by
  apply alternative W19FiveCutLookup.entries W19FiveCutLookup.checked P bad f hf floor win zeroPair (zeroPair_solved floor)
  intro t ht
  exact small_of_trace t (smallTraces t ht).1 (smallTraces t ht).2

def Large (P : Pay V V) (z : Result) : Prop := P z ∧ ¬small z

theorem thin (P : Pay V V) (bad : ¬P none) (noTriangle : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) :
    ∃ h : ℕ→ℕ, StrictMono h ∧ RootWin (f∘h) (Large P) floor := by
  classical
  let select (z : Result) := decide (small z)
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  obtain ⟨h,hh,flag,w⟩ := chooseLabel t P select f win
  cases flag with
  | false =>
    refine ⟨h,hh,LabelledGame.outcomeTrue_mono t ?_ (f∘h) w⟩
    rintro z ⟨hp,he⟩
    exact ⟨hp,of_decide_eq_false he⟩
  | true =>
    let Q : Pay V V := fun z => P z ∧ select z=true
    have tq : Triangle Q := alternative W19FiveCutLookup.entries W19FiveCutLookup.checked Q (fun z => bad z.1)
      (f∘h) (hf.comp hh) floor w zeroPair (zeroPair_solved floor)
      (fun tr ok => (show small tr.label from of_decide_eq_true ok.2))
    obtain ⟨a,b,c,l,r,l',r',l'',r'',s,i,j,k⟩ := tq
    exact (noTriangle ⟨a,b,c,l,r,l',r',l'',r'',s,i.1,j.1,k.1⟩).elim

theorem large_cuts {floor : ℕ} {P : Pay V V} (t : Trace floor)
    (accepted : Large P t.label) (inside : t.side=true) :
    6≤t.leftEvents.count .cut ∧ 5≤t.rightEvents.count .cut := by
  have bal := W19ActualCutBalance.inside t inside
  have hi : ¬t.leftEvents.count .cut≤5 := fun low => accepted.2 (small_of_trace t inside low)
  omega
end W19InsideSixCuts
