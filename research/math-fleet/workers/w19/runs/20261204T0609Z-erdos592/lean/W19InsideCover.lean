/- SPDX-License-Identifier: Apache-2.0
Combine one separately replayable trace class with a finite checked list.
The same thinned subsequence is shared across the three copies of the
selected payoff. The exceptional one-left/zero-right case has its own replay.
-/
import W19ZeroRightFinish
namespace W19InsideCover
open W19PlainFinish W19ControlShape W19RecordedChoice W19MarkedCuts W19ShapeCodec W19GlobalTurns
  W19LateBranchRules W19FamilyReduction W19CertifiedCover W19ActualTraceCover W19ExactChoices

def Solves (special : Result→Prop) (floor : ℕ) : Prop :=
  ∀ (Q : Pay V V), (¬Q none) → (∀ z,Q z → special z) →
    ∀ (f : ℕ→ℕ), StrictMono f → RootWin f Q floor → Triangle Q

/-- The cover is imposed on physical traces alone. The special subpayoff
can use a different replay argument from every checked word on the list. -/
theorem alternative (entries : List Entry) (checked : entries.all Checks=true)
    (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor) (special : Result→Prop) (solve : Solves special floor)
    (covered : ∀ t : Trace floor, P t.label → special t.label ∨ ∃ e∈entries,Covers e t.label) :
    Triangle P := by
  classical
  let label (z : Result) := decide (special z)
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  obtain ⟨h,hh,flag,hw⟩ := chooseLabel t P label f win
  let Q : Pay V V := fun z => P z ∧ label z=flag
  have badQ : ¬Q none := fun z => bad z.1
  have tri : Triangle Q := by
    cases flag with
    | true => exact solve Q badQ (fun _ hz => of_decide_eq_true hz.2) (f∘h) (hf.comp hh) hw
    | false =>
      apply W19ActualTraceCover.triangle entries checked Q badQ (f∘h) (hf.comp hh) floor hw
      intro tr ok
      rcases covered tr ok.1 with hs | he
      · exact (of_decide_eq_false ok.2 hs).elim
      · exact he
  obtain ⟨x,y,z,l,r,l',r',l'',r'',s,a,b,c⟩ := tri
  exact ⟨x,y,z,l,r,l',r',l'',r'',s,a.1,b.1,c.1⟩

def zeroPair : Result → Prop
  | none => False
  | some ((l,_),(r,_),_) => l=[1,0,0] ∧ r=[0]

theorem zeroPair_solved (floor : ℕ) : Solves zeroPair floor := by
  intro Q bad only f hf win
  let g : Family := ⟨f,hf,[1,0,0],[0],Q,bad,fun _ _ _ _ _ h => only _ h⟩
  exact W19ZeroRightFinish.singleton g rfl rfl floor win

/-- For an inside payoff it suffices to cover chronological counts
(L,R)=(c,c−1) with c≥2. The one-cut case is closed by the zero-root replay.
The covered branch may use any independent upper bound available on P. -/
theorem inside (entries : List Entry) (checked : entries.all Checks=true)
    (P : Pay V V) (bad : ¬P none) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor)
    (isInside : ∀ t : Trace floor,P t.label → t.side=true)
    (cover : ∀ t : Trace floor,P t.label → 2≤t.leftEvents.count .cut →
      t.rightEvents.count .cut=t.leftEvents.count .cut-1 → ∃ e∈entries,Covers e t.label) :
    Triangle P := by
  apply alternative entries checked P bad f hf floor win zeroPair (zeroPair_solved floor)
  intro t ht
  have bal := W19ActualCutBalance.inside t (isInside t ht)
  by_cases hz : t.rightEvents.count .cut=0
  · exact Or.inl (W19ActualCutBalance.insideZero t (isInside t ht) hz)
  · exact Or.inr (cover t ht (by omega) (by omega))

end W19InsideCover
