module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x15
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨32769, 28, 16, 0x30be17420004284ec4807c041b08194838041f499c0a34041f0db6a820040bc7a3835c041491110d980427451ef3940438018783800405950a68fc0430b9ae12b8043509500bb4040b0b984aa00407603bf9dc042227a8181804265a44621404000000020004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 17 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 17 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 17 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 17 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 17 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (tape_leaf tape sound 17 7 64 16 (by decide) (by decide +kernel))
              (tape_leaf tape sound 17 39 64 15 (by decide) (by decide +kernel)))
            (branch (a := 23) (p := 32)
              (tape_leaf tape sound 17 23 64 17 (by decide) (by decide +kernel))
              (tape_leaf tape sound 17 55 64 13 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 17 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤17 ∧ gstep (tr (row n 32769)) (cut n+d)=false :=
  finish (q := 32769) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (32769 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x15
