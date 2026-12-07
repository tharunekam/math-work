module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x12
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4097, 28, 8, 0x4390b6ac0041f3830a6bc0405ccbdb7f8042cbca21f7404375799eb6004220182791c041523ea52d8042cc707c65404000000004004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 12 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 12 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 12 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 12 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 12 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 12 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 12 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 12 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 12 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 12 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (tape_leaf tape sound 12 7 32 12 (by decide) (by decide +kernel))
            (tape_leaf tape sound 12 23 32 12 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 12 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤12 ∧ gstep (tr (row n 4097)) (cut n+d)=false :=
  finish (q := 4097) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(12+1) = (4097 : Nat) % 2^(12+1)) :
    ∃ d, d≤12 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x12
