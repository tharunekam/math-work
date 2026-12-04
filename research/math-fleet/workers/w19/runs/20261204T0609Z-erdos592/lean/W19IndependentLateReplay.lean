/- SPDX-License-Identifier: Apache-2.0
Full actual playback for the independent late-quota family in three height-three
increasing pair games. All marked headers are selected on their active turns.
The output retains six records on three shared physical tuples.
-/
import W19CompletePrefix
import W19StackSeam

namespace W19IndependentLateReplay
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19ControlShape W19RecordedChoice
  W19LocalChoice W19LateControlDigits W19PrefixLive W19GlobalTurns W19LateBranchRules
  W19FirstEight W19CDiscloses W19BDiscloses W19CompletePrefix W19LateCursorStack
  W19StackSeam W19LiveCursorTail W19ClockTraps

theorem carryRow (p : Position 3) (xs : List HeaderReader) (shape : pending p.stack=[xs,[],[]]) :
    ∃ i : Input V, i.retained.map Prod.fst=xs ∧
      script i false=p.script false ∧ script i true=p.script true := by
  rcases p with ⟨k,v⟩
  cases k with
  | frame c up =>
    obtain ⟨he,hu⟩ := List.cons.inj shape
    obtain ⟨i,h1,h2,h3⟩ := rowInput c up v (by rw [hu]; simp)
    exact ⟨i,h1.trans he,h2,h3⟩

def Accepted (g : Game) (u v r : ℕ) : Prop :=
  ∃ x y z side,
    g.P (some ((leftDigits u,x),(rightDigits u,y),side)) ∧
    g.Q (some ((leftDigits v,x),(rightDigits v,z),true)) ∧
    g.R (some ((leftDigits (r+4),y),(rightDigits (r+4),z),true))

theorem close (g : Game) (u v r : ℕ)
    (h : Live g (aLate u v).slot (bLate u r []).slot (cLate v r []).slot false false false) :
    Accepted g u v r := by
  obtain ⟨i,j,k,s,hp,hq,hr⟩ := h
  obtain ⟨pi,si,il,ir⟩ := carryRow i.val _ i.property
  obtain ⟨pj,sj,jl,jr⟩ := carryRow j.val _ j.property
  obtain ⟨pk,sk,kl,kr⟩ := carryRow k.val _ k.property
  apply recordedReplay g.f g.mono g.P g.Q g.R g.badP g.badQ g.badR _ _ _ _ _ _
    u v r pi pj pk si sj sk s 0
  · rw [il,jl]
    exact hp
  · rw [ir,kl]
    exact hq
  · rw [jr,kr]
    exact hr

theorem replay (g : Game) (ab ac bc : ℕ)
    (hp : PairTurn g.f g.P true (markCounts (root 2) []) (markCounts (root 2) []) ab)
    (hq : PairTurn g.f g.Q true (markCounts (root 2) []) (markCounts (root 2) []) ac)
    (hr : PairTurn g.f g.R true (markCounts (root 2) []) (markCounts (root 2) []) bc) :
    ∃ u v r, Accepted g u v r := by
  have start : Live g initial initial initial true true true :=
    ⟨(),(),(),⟨ab,ac,bc⟩,hp,hq,hr⟩
  obtain ⟨u,v,r,h⟩ := allCuts g start
  exact ⟨u,v,r,close g u v r h⟩

end W19IndependentLateReplay
