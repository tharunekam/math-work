module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue01
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2, 28, 8, 0x3010cb0ecc08316ebf49f6a00f961072a6d80efc3283db502d7e54cbcb48201b2a1e8ee03c40e3a0b6980b53ea452a10000000000008⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 1 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 1 0 8 1 (by decide) (by decide +kernel))
        (tape_leaf tape sound 1 4 8 1 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 1 2 8 1 (by decide) (by decide +kernel))
        (tape_leaf tape sound 1 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 1 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 1 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 1 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 1 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤1 ∧ gstep (tr (row n 2)) (cut n+d)=false :=
  finish (q := 2) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(1+1) = (2 : Nat) % 2^(1+1)) :
    ∃ d, d≤1 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue01
