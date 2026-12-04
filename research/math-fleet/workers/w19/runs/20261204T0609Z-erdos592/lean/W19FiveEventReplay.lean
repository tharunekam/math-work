/- SPDX-License-Identifier: Apache-2.0
Two left leaves and one right leaf per pair in a single leaf block.
The three owners' physical leaf plans are TT, TS, and T.
-/
import W19ExactWord
namespace W19FiveEventReplay
open W19ClockTraps W19PredictedHeader W19GlobalTurns W19FamilyReduction W19ExactChoices
  W19ExactEmissions W19ExactBoard W19ExactWord

def leftDigits : List ℕ := [1,0,1]
def rightDigits : List ℕ := [1,0,0]

def block (rest : List HeaderReader) : Command :=
  .fresh .both [] (.down .both [] (.down .both rest .stay))

def word : List Event :=
  [⟨.a,.both,block [.both]⟩,⟨.b,.both,block [.second]⟩,⟨.c,.both,block []⟩,
   ⟨.a,.both,.again []⟩,⟨.b,.second,.again []⟩]

theorem accepted : accepts leftDigits rightDigits word=true := rfl

theorem counts : (run leftDigits rightDigits start word).map Board.counts=some ⟨3,3,3⟩ := rfl

theorem rejectsWrongMask :
    accepts leftDigits rightDigits (word.take 4++[⟨.b,.first,.again []⟩])=false := rfl

theorem rejectsPrematureFinish : accepts leftDigits rightDigits (word.take 4)=false := rfl

theorem rejectsWrongTurn :
    accepts leftDigits rightDigits (word.take 3++[⟨.b,.second,.again []⟩]++word.drop 3)=false := rfl

theorem rejectsUnreadAncestor :
    closing ⟨some ⟨[],[],[]⟩,some ⟨[],[],[]⟩,some ⟨[[],[.both],[]],[],[]⟩,⟨3,3,3⟩⟩=false := rfl

theorem triangle (g : Family) (hl : g.leftRecord=leftDigits) (hr : g.rightRecord=rightDigits)
    (floor : ℕ) (h : RootWin g.f g.pay floor) : ExactTriangle g :=
  certificate g word (by simpa only [hl,hr] using accepted) floor h

end W19FiveEventReplay
