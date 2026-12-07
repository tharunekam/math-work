module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x14
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨16385, 28, 16, 0x3cb2274100042b0c47a57c042fb2256538042fec61853404186bde39200416879ed65c042723332c98043d07ac8094043c9622c2800436c193d3fc04329553fdb8041d8d8436b40439d34c15a004161f2426dc040ec73a83180419c2baaf1404000000010004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 14 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 14 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 14 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 14 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 14 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 14 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 14 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 14 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 14 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 14 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (tape_leaf tape sound 14 7 64 14 (by decide) (by decide +kernel))
              (tape_leaf tape sound 14 39 64 14 (by decide) (by decide +kernel)))
            (branch (a := 23) (p := 32)
              (tape_leaf tape sound 14 23 64 14 (by decide) (by decide +kernel))
              (tape_leaf tape sound 14 55 64 13 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 14 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤14 ∧ gstep (tr (row n 16385)) (cut n+d)=false :=
  finish (q := 16385) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(14+1) = (16385 : Nat) % 2^(14+1)) :
    ∃ d, d≤14 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x14
