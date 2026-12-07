module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨65552, 28, 64, 0x12932b4400400e492496d6b80f23599a8b30137e7ea8b728324155b5570002804257a1f821cb103235701d858f20476823f01d1225403f0effe763b8309334e80030368a60d8d42833de1bbf94003ad03a41f0f838b385a2c07019c3e662e46818957c0bc0400f9b5f6296b820be251ecb3012483ad8f728189e6de417003170bad6e1f8083de6fe75701aaf7c48076820d90070e54024a7deada3b80c306da840302e7ca4e514281f9483fbd4002340f3ea30f82c3831b780702c22eefc24683f7f60c6004008dc600cd6b83322f87c8b301a1da766b728295560a3570031848e9da1f83d47dc7435700040dc3a476836b5bb98254013912ecd63b83aaa055e00302d4bd08ad4282335a3e194002b8cd26ff0f82e829750c0702bba2cece4681270a77dc04004c6f40896b839b043e8cb30268def9ef7280def044e17001420b828e1f808170e807570053e2772076813d696bee5401fbdfd5ba3b82f397fa6403019e03ae7142821d746e9d4002ad6b3b430f83a8a8afd80700c5710e22468000000040040⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 19 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 19 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 19 8 64 6 (by decide) (by decide +kernel))
              (branch (a := 40) (p := 64)
                (branch (a := 40) (p := 128)
                  (tape_leaf tape sound 19 40 256 15 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 19 168 256 19 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 19 104 128 14 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 19 24 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 19 56 64 8 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 19 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 19 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 19 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 19 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 19 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤19 ∧ gstep (tr (row n 65552)) (cut n+d)=false :=
  finish (q := 65552) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (65552 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x16
