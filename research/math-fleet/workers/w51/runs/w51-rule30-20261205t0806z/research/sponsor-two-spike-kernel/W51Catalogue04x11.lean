module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2064, 28, 16, 0x2640a11fa0400466b908b6b81d2c22d5ab303ef78f06172835fe66c0f70024e3e6e881f8137163b1d5703a65026da76810746f9185401674d5b0c3b824d5de7b60300b3d1ff4f42837085051b40018a347aa50f82faffc63e0700db16b2f8468000000002040⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 11 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 11 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 11 8 64 6 (by decide) (by decide +kernel))
              (tape_leaf tape sound 11 40 64 11 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 11 24 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 11 56 64 8 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 11 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 11 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 11 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 11 10 16 3 (by decide) (by decide +kernel)))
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
    ∃ d, d≤11 ∧ gstep (tr (row n 2064)) (cut n+d)=false :=
  finish (q := 2064) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (2064 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x11
