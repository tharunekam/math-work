module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x04
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨17, 28, 8, 0x2d5f8936c0442af503788cc42bcb179aa3441d78e8c315c4382f6b4ac4443612963c78c411c51cacd7441af1ab4521c4000000000044⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 5 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 5 0 8 5 (by decide) (by decide +kernel))
        (tape_leaf tape sound 5 4 8 5 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 5 2 8 4 (by decide) (by decide +kernel))
        (tape_leaf tape sound 5 6 8 5 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 5 1 8 4 (by decide) (by decide +kernel))
        (tape_leaf tape sound 5 5 8 4 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 5 3 8 4 (by decide) (by decide +kernel))
        (tape_leaf tape sound 5 7 8 4 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤5 ∧ gstep (tr (row n 17)) (cut n+d)=false :=
  finish (q := 17) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(5+1) = (17 : Nat) % 2^(5+1)) :
    ∃ d, d≤5 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x04
