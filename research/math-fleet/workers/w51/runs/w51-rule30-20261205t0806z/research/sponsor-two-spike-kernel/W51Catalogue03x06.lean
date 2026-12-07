module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x06
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨72, 28, 32, 0xc3ae86c41200c68040e3a5823bbaeddf2d013c60ca0f6c82204f12dc46019525093691823f134da4a9003ae62b66a883ef265cf27203cd2cddc50581190e062dcd02ddc88b78cc81948e5cf7a60192f0cb98f1806b37467f490382528fb80880ef8b3baf120325637f4aa580a142b7482d03a7e251d86c80b6b582c146038e6d693f91822c332affa90302c511a9a8829a966e9b7200f8a5340605815db981f0cd029ddc5d13cc81fdcce5a0a600cf30c339f1835c5ad7b8490368c83b45088000000000120⟩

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
              (branch (a := 48) (p := 64)
                (tape_leaf tape sound 11 48 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 11 112 128 11 (by decide) (by decide +kernel)))))
          (tape_leaf tape sound 11 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 11 4 32 5 (by decide) (by decide +kernel))
            (branch (a := 20) (p := 32)
              (tape_leaf tape sound 11 20 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 11 52 64 7 (by decide) (by decide +kernel))))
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
    ∃ d, d≤11 ∧ gstep (tr (row n 72)) (cut n+d)=false :=
  finish (q := 72) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (72 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x06
