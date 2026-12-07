module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x12
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4608, 28, 64, 0x3216cc9848002a9cadb37cf8154395d8d470373f3c0080680887fd4cb4403a38cf2aaab827d52adf4730316e8128cb2832f390b1530030cb27e085f80cdb969f29702ce5632d4b68184794a719401d277672bfb80779ffa8b4300722e2e04028050d1ad530001871b7aef4f83872fb5f6c7018705ffc78680841d8bc6c401068b96be2b80b62dedbff3003907c82a328195cacbc0b0013d9d13c5df816056c5f21703bf14cb7b3681ca2fdda11403e65b63db7b83c13dc63ac302cb9c634782804767b15c80025de2db6fcf810db657054701ee28cc500681bb6b4fd34403dd80fd72ab80e195b0dc7303ee437484b28312e95a6d3003a60c36405f82740a299a9702eec068bcb683ea112a999400c2b64d23fb8136c7d2734300a736d93c0280f7815c0b0002f10e77874f80ebe72fdec703ffa3cfff8681365d6c4ec401366680662b8140bacc57f302582bc6e23280b69cd928b00002b231dddf83a9d5328a1702ba751bc33682aa843d391403134598037b824a1d3d02c3023077dcef828000000004800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 15 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 15 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 15 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 15 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (tape_leaf tape sound 15 24 256 13 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 15 152 256 15 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 15 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 15 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 15 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 15 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 15 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 15 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 15 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 15 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 15 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤15 ∧ gstep (tr (row n 4608)) (cut n+d)=false :=
  finish (q := 4608) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (4608 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x12
