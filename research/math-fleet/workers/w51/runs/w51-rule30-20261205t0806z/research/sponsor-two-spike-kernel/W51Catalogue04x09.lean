module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x09
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨528, 28, 16, 0x103f268d2840058c9283ceb815d68036833023d52692ef2827e179669f000f30d7c2c9f808d35bd7cd702ea53d82cf6805402ab45d402c4ed71edbb83f396b132830216a684bdc283ba052761c003ef16ffd48f8305f258ec87033a9616d2c68000000000840⟩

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
              (tape_leaf tape sound 10 8 64 6 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 40 64 9 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 10 24 64 10 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 56 64 8 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤10 ∧ gstep (tr (row n 528)) (cut n+d)=false :=
  finish (q := 528) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(10+1) = (528 : Nat) % 2^(10+1)) :
    ∃ d, d≤10 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x09
