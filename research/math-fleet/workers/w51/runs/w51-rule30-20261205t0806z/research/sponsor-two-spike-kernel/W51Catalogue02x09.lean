module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x09
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨516, 28, 32, 0x15a84a6a88103e31dabd4a082e41593a28a01c8878cbe8d80ad554a7b95032ee94cdd1483f77b050cce004fc991e009822e1bfa3e4102f96a80a36080558002bc4a032daf5e79cd80999c8994d502fcc4daf15480e7ad9e948e03073ee9bfc9801e339c0b01010a4540c52083e0b8c5080a035ce247940d8383fbcd9b15005014d4049483d341772a4e00ab6202148980de91f806c101ab20ea27e0800c99da1fca012e072b6a4d81a285c7d15501edb7b057d481514233530e01350f66cc498000000000810⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 11 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 11 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 11 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 11 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 11 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 11 12 32 5 (by decide) (by decide +kernel))
            (branch (a := 28) (p := 32)
              (branch (a := 28) (p := 64)
                (tape_leaf tape sound 11 28 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 92 128 11 (by decide) (by decide +kernel)))
              (branch (a := 60) (p := 64)
                (tape_leaf tape sound 11 60 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 124 128 9 (by decide) (by decide +kernel)))))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (branch (a := 2) (p := 32)
              (branch (a := 2) (p := 64)
                (tape_leaf tape sound 11 2 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 66 128 10 (by decide) (by decide +kernel)))
              (branch (a := 34) (p := 64)
                (tape_leaf tape sound 11 34 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 98 128 9 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 11 18 32 7 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 11 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 11 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 11 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 11 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 11 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 11 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤11 ∧ gstep (tr (row n 516)) (cut n+d)=false :=
  finish (q := 516) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (516 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x09
