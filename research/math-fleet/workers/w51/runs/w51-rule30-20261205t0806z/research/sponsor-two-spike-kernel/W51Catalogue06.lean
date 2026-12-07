module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue06
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨64, 28, 16, 0x2d392dcac9002c377ee31bf800c7d676df70202428d2b96801d0ff681f40124dd2c4b9b8307e13b4ca3017ce97c1a2281fa21dd39e002a1a51a806f81a79d0fbfe700901da5c0e6805bc5726c6403c1c5c8860b836f18e4cb5301edc6e89bd28000000000100⟩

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
              (tape_leaf tape sound 7 24 64 6 (by decide) (by decide +kernel))
              (tape_leaf tape sound 7 56 64 7 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤7 ∧ gstep (tr (row n 64)) (cut n+d)=false :=
  finish (q := 64) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(7+1) = (64 : Nat) % 2^(7+1)) :
    ∃ d, d≤7 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue06
