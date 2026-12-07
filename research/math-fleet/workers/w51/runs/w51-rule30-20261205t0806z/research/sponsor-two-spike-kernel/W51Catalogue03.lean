module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8, 28, 16, 0x1aa0b7f5c020347a1edec158146c25514fd02f13348f41c83d3ec53f8f603828af038618050173d8119015f8c08fb58833e67789fe2022e3d0f25b582e53d259a9d0268dd51923c80c214f273960115f675b90180bbf2914179023db18347f88000000000020⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 11 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 11 0 32 4 (by decide) (by decide +kernel))
            (branch (a := 16) (p := 32)
              (tape_leaf tape sound 11 16 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 11 48 64 11 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 11 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 11 4 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 11 20 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 11 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 11 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 11 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 11 26 32 5 (by decide) (by decide +kernel))))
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
    ∃ d, d≤11 ∧ gstep (tr (row n 8)) (cut n+d)=false :=
  finish (q := 8) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (8 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03
