module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x06
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨68, 28, 8, 0xa16dbf115103c6773efab083e3749937ba0048ab81669d81bc4cbf0725012ff9906e8481227beb2e9e02bcd1716b998000000000110⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 7 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 7 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 7 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 7 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 7 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 7 12 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 7 28 32 7 (by decide) (by decide +kernel)))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (tape_leaf tape sound 7 2 32 7 (by decide) (by decide +kernel))
            (tape_leaf tape sound 7 18 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 7 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 7 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 7 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 7 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤7 ∧ gstep (tr (row n 68)) (cut n+d)=false :=
  finish (q := 68) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(7+1) = (68 : Nat) % 2^(7+1)) :
    ∃ d, d≤7 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x06
