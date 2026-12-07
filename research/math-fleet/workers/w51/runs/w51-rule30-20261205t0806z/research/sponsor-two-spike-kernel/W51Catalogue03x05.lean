module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x05
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨40, 28, 32, 0x2d17e5f380a0106edcec40d8386a367ab15004818455494811b10cdda4e02010cd764898007f14b56c100b18e0ed7e082432a760fca01c2e773fa4d82f9b7c14155000a48d467d481c0c555a30e00e07c1cdc4981a420cfb081006a7e654ca082a163a9aa8a031e7f4a568d8105810a139503be7740251481e33fcaa4ce0281a00528098395deded641031a67fa2b6083dc2b13e44a019237d2c1cd8253c1891cd5014fe737695481e11a405c8e01eb918447c9812916f3830100f6ce26bd2080000000000a0⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 11 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 11 0 32 4 (by decide) (by decide +kernel))
            (tape_leaf tape sound 11 16 32 5 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 11 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (branch (a := 4) (p := 32)
              (branch (a := 4) (p := 64)
                (tape_leaf tape sound 11 4 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 68 128 9 (by decide) (by decide +kernel)))
              (branch (a := 36) (p := 64)
                (tape_leaf tape sound 11 36 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 100 128 9 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 11 20 32 5 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 11 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 11 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (branch (a := 10) (p := 32)
              (branch (a := 10) (p := 64)
                (tape_leaf tape sound 11 10 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 74 128 9 (by decide) (by decide +kernel)))
              (branch (a := 42) (p := 64)
                (tape_leaf tape sound 11 42 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 106 128 11 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 11 26 32 7 (by decide) (by decide +kernel))))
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
    ∃ d, d≤11 ∧ gstep (tr (row n 40)) (cut n+d)=false :=
  finish (q := 40) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (40 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x05
