module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x08
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨257, 28, 8, 0x86587660404375fa4fb50040b0839536c043e1941eda8043f2a65e5a4040d950f4770042071d05b4c0429f522950804000000000404⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 8 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 8 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 8 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 8 1 8 8 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 8 3 8 8 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 7 8 8 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤8 ∧ gstep (tr (row n 257)) (cut n+d)=false :=
  finish (q := 257) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(8+1) = (257 : Nat) % 2^(8+1)) :
    ∃ d, d≤8 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x08
