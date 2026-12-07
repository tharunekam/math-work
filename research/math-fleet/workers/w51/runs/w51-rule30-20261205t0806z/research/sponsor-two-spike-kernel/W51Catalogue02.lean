module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4, 28, 32, 0x2d993af4010101a2fd722082b62519e10a02ec0a8c2f0d8156d72fae150365cee731948232ceddc94e018a2ef9578980f72c5b8dc100bd9d9018e080860bc5ceca00a199ebed4d82e14543745502f20282bed4831cd051de0e03fe053d7149803f2c750f81001871f28fa081dd18cadb8a009b2da4ed8d8289fad56e9501f3422ed81480777b6c3fce00f5a23d9b098246ece4e9410359a6f704608087c21c214a037cd14b66cd80be887ae9d503da76e41054819a8202098e031e8403bec98000000000010⟩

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
                (tape_leaf tape sound 11 28 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 92 128 9 (by decide) (by decide +kernel)))
              (branch (a := 60) (p := 64)
                (tape_leaf tape sound 11 60 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 124 128 11 (by decide) (by decide +kernel)))))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (branch (a := 2) (p := 32)
              (branch (a := 2) (p := 64)
                (tape_leaf tape sound 11 2 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 66 128 9 (by decide) (by decide +kernel)))
              (branch (a := 34) (p := 64)
                (tape_leaf tape sound 11 34 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 98 128 11 (by decide) (by decide +kernel))))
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
    ∃ d, d≤11 ∧ gstep (tr (row n 4)) (cut n+d)=false :=
  finish (q := 4) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (4 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02
