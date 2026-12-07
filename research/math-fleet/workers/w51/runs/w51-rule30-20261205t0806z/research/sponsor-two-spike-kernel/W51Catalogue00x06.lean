module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x06
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨65, 28, 8, 0x2caa9778c1042201a8c54f041c4f530025043928bc23b30419fe6bac11042805ef9f9f04296f1ebeb5041ed9c807a304000000000104⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 11 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 11 0 16 8 (by decide) (by decide +kernel))
          (tape_leaf tape sound 11 8 16 9 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 11 4 8 6 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 11 2 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 11 10 16 8 (by decide) (by decide +kernel)))
        (branch (a := 6) (p := 8)
          (branch (a := 6) (p := 16)
            (tape_leaf tape sound 11 6 32 11 (by decide) (by decide +kernel))
            (tape_leaf tape sound 11 22 32 11 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 11 14 16 9 (by decide) (by decide +kernel)))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 11 1 8 6 (by decide) (by decide +kernel))
        (tape_leaf tape sound 11 5 8 6 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 11 3 8 6 (by decide) (by decide +kernel))
        (tape_leaf tape sound 11 7 8 6 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤11 ∧ gstep (tr (row n 65)) (cut n+d)=false :=
  finish (q := 65) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(11+1) = (65 : Nat) % 2^(11+1)) :
    ∃ d, d≤11 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x06
