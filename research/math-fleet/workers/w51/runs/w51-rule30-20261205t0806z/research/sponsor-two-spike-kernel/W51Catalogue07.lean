module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue07
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨128, 28, 16, 0x2ff9644e82001456188f4af8265f644aca702e5fd8c30a682cb0d7bc72401b2d0f3dacb82ece46665930077a0f59012821792c458500326d8327a7f82ae52aa7fb70373b1b086d6823f3a6982b40242c3e484db8351d8e7506303db385755e28000000000200⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 7 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 7 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 7 8 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 7 40 64 7 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 7 24 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 7 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 7 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 7 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 7 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 7 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 7 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 7 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 7 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤7 ∧ gstep (tr (row n 128)) (cut n+d)=false :=
  finish (q := 128) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(7+1) = (128 : Nat) % 2^(7+1)) :
    ∃ d, d≤7 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue07
