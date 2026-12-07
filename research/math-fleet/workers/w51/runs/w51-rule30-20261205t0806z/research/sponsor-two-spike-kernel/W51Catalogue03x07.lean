module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x07
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨136, 28, 16, 0x2765b7a682203078363b7f5814a652b695d030c654319fc8122cb7daf5600fbe06cc7c18052ba6ebb39035ae465af3880b65af1ce4202aa1d5c05d5800de5f9e6bd01beb0018b5c826bab3456b603d5251442218031b3b6add90179a78a7c188000000000220⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 8 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 8 0 32 4 (by decide) (by decide +kernel))
            (branch (a := 16) (p := 32)
              (tape_leaf tape sound 8 16 64 8 (by decide) (by decide +kernel))
              (tape_leaf tape sound 8 48 64 7 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 8 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 8 4 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 8 20 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 8 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 8 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 8 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 8 26 32 5 (by decide) (by decide +kernel))))
        (tape_leaf tape sound 8 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 8 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 8 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 8 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤8 ∧ gstep (tr (row n 136)) (cut n+d)=false :=
  finish (q := 136) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(8+1) = (136 : Nat) % 2^(8+1)) :
    ∃ d, d≤8 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x07
