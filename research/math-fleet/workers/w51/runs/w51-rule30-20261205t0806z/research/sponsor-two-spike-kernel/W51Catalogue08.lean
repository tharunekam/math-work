module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue08
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨256, 28, 16, 0x13617c2e840024d09d8900f812361032907000be93381468373e1b6d504001978f4706b81ca922221b302cce8a3de72809f0030f0700280b2a14d1f82161735c257024ea12a017682e9617309540250ec077f3b829444f5030303accb488c428000000000400⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 10 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 10 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 10 8 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 40 64 8 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 10 24 64 10 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 10 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 10 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 10 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 10 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 10 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 10 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 10 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 10 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 10 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤10 ∧ gstep (tr (row n 256)) (cut n+d)=false :=
  finish (q := 256) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(10+1) = (256 : Nat) % 2^(10+1)) :
    ∃ d, d≤10 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue08
