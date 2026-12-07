module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x10
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1025, 28, 16, 0x105bfae010043d0f6f60ac043612a8a7e804099a47a0e4041f629fc7b004145781c30c0400b9ec08c8043c6047dac404333bc4ff100431e8792dac0429e92cd4e80406ea8c91e40410a7939cb0042fb3adc80c041f948a0bc8042d8c1a3fc404000000001004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 18 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 18 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 18 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 18 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 18 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 18 1 16 9 (by decide) (by decide +kernel))
          (branch (a := 9) (p := 16)
            (tape_leaf tape sound 18 9 32 12 (by decide) (by decide +kernel))
            (tape_leaf tape sound 18 25 32 12 (by decide) (by decide +kernel))))
        (tape_leaf tape sound 18 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (branch (a := 3) (p := 16)
            (tape_leaf tape sound 18 3 32 12 (by decide) (by decide +kernel))
            (tape_leaf tape sound 18 19 32 13 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 18 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (tape_leaf tape sound 18 7 16 10 (by decide) (by decide +kernel))
          (branch (a := 15) (p := 16)
            (branch (a := 15) (p := 32)
              (tape_leaf tape sound 18 15 64 14 (by decide) (by decide +kernel))
              (tape_leaf tape sound 18 47 64 18 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 18 31 32 11 (by decide) (by decide +kernel))))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤18 ∧ gstep (tr (row n 1025)) (cut n+d)=false :=
  finish (q := 1025) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(18+1) = (1025 : Nat) % 2^(18+1)) :
    ∃ d, d≤18 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x10
