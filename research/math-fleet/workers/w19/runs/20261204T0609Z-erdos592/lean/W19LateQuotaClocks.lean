import W19OddFlatTail

/-!
Concrete clock specialization for the independently sized, late-quota
nonflat marked family. The 31-event prefix carries its actual physical
gaps and ends at (15,15,23); the remaining branch uses the all-odd
theorem. This file checks clock legality, not actual game playback.
-/

namespace W19LateQuotaClocks

open W19ClockTraps W19EventModel W19NestFirstClocks W19OddFlatTail

def firstGaps (k : ℕ) : List ℕ := [1,1,1,2,1,3,2] ++ List.replicate (k+1) 1
def secondGaps (k : ℕ) : List ℕ := [1,3] ++ List.replicate (k+5) 1

def familyEnds (u v r : ℕ) : Clocks :=
  ⟨15+2*(u+1),15+2*(v+1),23+2*(r+1)⟩

theorem quotas_match (u v r : ℕ) :
    let e := familyEnds u v r
    e.ab = (firstGaps u).length+(secondGaps u).length+2 ∧
    e.ac = (firstGaps v).length+(secondGaps v).length+2 ∧
    e.bc = (firstGaps (r+4)).length+(secondGaps (r+4)).length+2 := by
  simp [familyEnds,firstGaps,secondGaps]
  omega

def lead : List Event :=
  [ev .a true true 0,
    ev .b true true 0,
    ev .c true true 0,
    ev .a true true 1,
    ev .b true true 1,
    ev .c true true 1,
    ev .a true true 1,
    ev .b false true 1,
    ev .c false true 3,
    ev .b false true 1,
    ev .c false true 1,
    ev .b false true 2,
    ev .c false true 1,
    ev .b false true 1,
    ev .c false true 1,
    ev .b false true 3,
    ev .c true true 1,
    ev .b true true 2,
    ev .a true true 1,
    ev .c true true 1,
    ev .b true true 1,
    ev .a true true 2,
    ev .c true true 1,
    ev .b true true 1,
    ev .a true true 1,
    ev .c true true 1,
    ev .b true true 1,
    ev .a true true 3,
    ev .c true true 1,
    ev .b true true 1,
    ev .a true true 2]

set_option maxRecDepth 2000 in
theorem lead_segment (u v r : ℕ) :
    Segment (familyEnds u v r) zeroClocks lead ⟨15,15,23⟩ := by
  simp (disch := omega) [Segment,ClockLegal,runClocks,lead,zeroClocks,ev,familyEnds,
    Legal,Ready,Cuttable,activeAB,activeAC,activeBC,cDone,advance,bit]
  repeat' apply And.intro
  all_goals omega

def word (u v r : ℕ) : List Event := lead ++ tailWord u v r 1

/-- BC's original independent parameter is r+4; u and v are unrestricted. -/
theorem complete (u v r : ℕ) : CompleteClocks (familyEnds u v r) (word u v r) :=
  (lead_segment u v r).append (odd_tail ⟨15,15,23⟩ u v r 1 rfl rfl rfl)

theorem runs (u v r : ℕ) : Runs (familyEnds u v r) zeroClocks (familyEnds u v r) :=
  (complete u v r).runs

end W19LateQuotaClocks
