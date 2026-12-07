module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x03
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨9, 28, 32, 0x20b5231c00243f35d93fa9641d135397e2a411da55d6d6e4166c9dca622430e5447333642ad9924430a415339f17cce4029188509024001899431964318ea18532a41a56a834e6e43108a8da72241d21f92043643e0964b7a0a43cc007381ce400e2c72c80243b82d98029641987faba62a41da5685c56e4189cfdf9e2242133dcd0b3642be4b249b0a43ec94e044ce427e5c26410241aa96bab99640a80df5bb2a43fa617fa66e43c634978f2240b55a61fc3642bf12c6220a42ed190c89ce4000000000024⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 15 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 15 0 8 3 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 4 8 3 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 15 2 8 3 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 6 8 3 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 15 1 8 3 (by decide) (by decide +kernel))
        (branch (a := 5) (p := 8)
          (branch (a := 5) (p := 16)
            (tape_leaf tape sound 15 5 32 8 (by decide) (by decide +kernel))
            (tape_leaf tape sound 15 21 32 8 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 15 13 16 5 (by decide) (by decide +kernel))))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 15 3 16 6 (by decide) (by decide +kernel))
          (branch (a := 11) (p := 16)
            (branch (a := 11) (p := 32)
              (tape_leaf tape sound 15 11 64 12 (by decide) (by decide +kernel))
              (tape_leaf tape sound 15 43 64 10 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 15 27 32 7 (by decide) (by decide +kernel))))
        (branch (a := 7) (p := 8)
          (tape_leaf tape sound 15 7 16 5 (by decide) (by decide +kernel))
          (branch (a := 15) (p := 16)
            (branch (a := 15) (p := 32)
              (tape_leaf tape sound 15 15 64 10 (by decide) (by decide +kernel))
              (branch (a := 47) (p := 64)
                (tape_leaf tape sound 15 47 128 14 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 111 128 15 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 15 31 32 8 (by decide) (by decide +kernel))))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤15 ∧ gstep (tr (row n 9)) (cut n+d)=false :=
  finish (q := 9) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (9 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x03
