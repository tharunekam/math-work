module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x10
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1032, 28, 32, 0x2838cd5710200dddd0421158293c9e4c5fd01dea99cd71c83443a8779f60120e31b896183acd6cc8219013fd1c8d85881f5f35148e200f724bc14b581de76459d9d017f1a774d3c8056d449469602312a5cb801809fe60b747903b75772ccf8827e4bdbdb020120fc245f1581ab2b8ae7fd03b749e6951c822309f5c3f600c8ceaf5f61816ac7c6101902c4d40a425882d954790ee200524314e6b5839289a8879d02429a07273c81972f836096010f935dd60181df9f1f8a79026d8443f6f88000000001020⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 13 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 13 0 32 4 (by decide) (by decide +kernel))
            (branch (a := 16) (p := 32)
              (tape_leaf tape sound 13 16 64 7 (by decide) (by decide +kernel))
              (branch (a := 48) (p := 64)
                (tape_leaf tape sound 13 48 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 112 128 13 (by decide) (by decide +kernel)))))
          (tape_leaf tape sound 13 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 13 4 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 13 20 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 13 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 13 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 13 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 13 26 32 5 (by decide) (by decide +kernel))))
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
    ∃ d, d≤13 ∧ gstep (tr (row n 1032)) (cut n+d)=false :=
  finish (q := 1032) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (1032 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x10
