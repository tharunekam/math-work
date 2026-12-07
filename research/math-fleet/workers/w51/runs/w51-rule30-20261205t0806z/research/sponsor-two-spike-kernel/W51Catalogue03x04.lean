module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x04
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨24, 28, 16, 0x3bd0ca7da0601db1a94575180dcfffe6be901d517d27ce8822b5b5a3bb2017d736905458016ad39468d033b054bce0c80afc2348ce6000494e77d3180c5732485090080741acd4880da3575f4d202d8214a1fe581b51e1cdd6d007a3a4492ac8000000000060⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 10 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (branch (a := 0) (p := 32)
              (tape_leaf tape sound 10 0 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 32 64 7 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 10 16 32 4 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 10 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (branch (a := 4) (p := 32)
              (tape_leaf tape sound 10 4 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 10 36 64 10 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 10 20 32 5 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 10 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 10 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 10 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 10 26 32 5 (by decide) (by decide +kernel))))
        (tape_leaf tape sound 10 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 10 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 10 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 10 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 10 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤10 ∧ gstep (tr (row n 24)) (cut n+d)=false :=
  finish (q := 24) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(10+1) = (24 : Nat) % 2^(10+1)) :
    ∃ d, d≤10 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x04
