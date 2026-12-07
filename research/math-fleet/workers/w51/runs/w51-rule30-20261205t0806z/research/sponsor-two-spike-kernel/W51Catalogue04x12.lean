module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x12
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4112, 28, 32, 0xda8fc4a40400ad2c0ce16b806e6f1a54b302bf732d47728307edf00970003acd59161f829b515f0f5700afebf52876817b7fb3165401e87757f23b814842ac2c0302f431f1994280e814e335400264625cdb0f83671849700701c50d51da4681e6d2bb880401f8a59b556b80eb49da60b300fcd764d37281078d090d700057ba9f121f81b91a4cfb5702c6a37b9c76821871b7aa54016446af8e3b8232ab65780303f9a8ee954283426085a14003b2022e570f831e36f2f40701a8a50c26468000000004040⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 13 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 13 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 13 8 64 6 (by decide) (by decide +kernel))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 13 40 128 13 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 104 128 13 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 13 24 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 13 56 64 8 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 13 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 13 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 13 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 13 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 13 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 13 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 13 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 13 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 13 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤13 ∧ gstep (tr (row n 4112)) (cut n+d)=false :=
  finish (q := 4112) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (4112 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x12
