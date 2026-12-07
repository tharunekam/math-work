module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x04
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨20, 28, 64, 0x2a929f0f005038e1ccbbea4809738c9a73e037aef1f73f982058480baf101337152719083c4c9f7561a023fc81284bd808b14e79ac501147c2724e4819b9cdd8afe00cf2b75a53981d2665f9eb1005767204350836a4d4d83da00ba8918eafd81873159920502bfe08bc0a481de63e9c53e010e41d15df9810ee94648f100b51dcc139083ebadfd101a0383ef704ebd83a336be80c502e7e74ffae481fe44cefcfe0383ecb52b398081f666d8b102957b7f61508318f1368dda001ab410bcfd81fd27f8740502397431e2a4839e782bab3e02392b9ee7f981700031cef1002ae82e55908073058fe21a01001a95b0bd836336d8bec502a36a75c8e48215a13776fe00502083713982f8f59ea2b100408984af5081880f2df7da02dd80bb06fd81dcf8085605029d5f00cca4817b1678693e01053cd189f982e2df874cf102888eb2779080f98f2f841a00b69cee4abd81f22e8b84c5000c693b16e480722b4110fe006b5ed65f398236210024b101df1bae4d5083b4bea999da007aa5b980fd8000000000050⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 13 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 13 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 13 8 32 4 (by decide) (by decide +kernel))
            (tape_leaf tape sound 13 24 32 5 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 13 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (branch (a := 12) (p := 32)
              (tape_leaf tape sound 13 12 64 8 (by decide) (by decide +kernel))
              (tape_leaf tape sound 13 44 64 9 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 13 28 32 5 (by decide) (by decide +kernel)))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (tape_leaf tape sound 13 2 32 6 (by decide) (by decide +kernel))
            (branch (a := 18) (p := 32)
              (branch (a := 18) (p := 64)
                (tape_leaf tape sound 13 18 128 11 (by decide) (by decide +kernel))
                (branch (a := 82) (p := 128)
                  (tape_leaf tape sound 13 82 256 12 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 13 210 256 13 (by decide) (by decide +kernel))))
              (tape_leaf tape sound 13 50 64 8 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 13 10 16 2 (by decide) (by decide +kernel)))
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
    ∃ d, d≤13 ∧ gstep (tr (row n 20)) (cut n+d)=false :=
  finish (q := 20) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (20 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x04
