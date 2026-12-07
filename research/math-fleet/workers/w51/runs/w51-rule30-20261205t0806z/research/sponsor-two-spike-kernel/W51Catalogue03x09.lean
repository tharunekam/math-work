module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x09
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨520, 28, 16, 0x21fea64728203108ebdbc9581b4ca9ec47d0263d9ef4b9c8344755afd7603691ddae0e180569734ff9902941b0c31d883f9bb243e62021ecde5eb3581d2ce4b5e1d03d881534ebc804186aaf116029463165f8181f7e5d57ef90359893804788000000000820⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 9 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 9 0 32 4 (by decide) (by decide +kernel))
            (branch (a := 16) (p := 32)
              (tape_leaf tape sound 9 16 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 9 48 64 9 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 9 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 9 4 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 9 20 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 9 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 9 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 9 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 9 26 32 5 (by decide) (by decide +kernel))))
        (tape_leaf tape sound 9 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 9 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 9 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 9 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 9 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤9 ∧ gstep (tr (row n 520)) (cut n+d)=false :=
  finish (q := 520) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(9+1) = (520 : Nat) % 2^(9+1)) :
    ∃ d, d≤9 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x09
