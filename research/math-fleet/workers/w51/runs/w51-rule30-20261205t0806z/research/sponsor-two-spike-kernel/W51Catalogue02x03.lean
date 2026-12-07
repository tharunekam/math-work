module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x03
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨12, 28, 64, 0x1580a53000302748e700d4281e618ac794000772bd79f0f81ba2e77ac0702de5d2cae4682162df23c0400942ff9a96b83106a996cb30212dae50f72823a79dac1700323b71aee1f815f8b7c67570249337f0076821a324a8e5403f3115e5a3b814b0e7a040303141dd2d1428145fd763d4002eb0dce230f80e12420f80701f418e1424682c33acee00400848cb64d6b8195f6b848b3000f1bbbeb7281115eddb57000571e245a1f8272aba7c35700ed9448247680ecb6f0025402f63be1563b8319b3796003025338a42d4282e72c18994000c2e3b97f0f83752d388c0700468bb64e46833be68b5c04024c6040096b81181a430cb3032ad5b06f72826fc8906170003272d20e1f82d22fa5875702eb517aa07682fa94016e54014b83e33a3b810851f4e40301d7a55df14281772e9c1d4001838159c30f80cf01f4580700918746a24682541a91c00400a25971ed6b81d631be28b3022375110b7282c4d44dd5700288bb46fa1f82366b08a357015dd94f847683cfb6fca254023d1d08f63b8000000000030⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (branch (a := 0) (p := 32)
              (tape_leaf tape sound 17 0 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 17 32 64 8 (by decide) (by decide +kernel)))
            (branch (a := 16) (p := 32)
              (branch (a := 16) (p := 64)
                (tape_leaf tape sound 17 16 128 14 (by decide) (by decide +kernel))
                (branch (a := 80) (p := 128)
                  (tape_leaf tape sound 17 80 256 15 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 17 208 256 17 (by decide) (by decide +kernel))))
              (tape_leaf tape sound 17 48 64 6 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 17 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 12 16 3 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 17 2 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 17 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 17 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 17 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤17 ∧ gstep (tr (row n 12)) (cut n+d)=false :=
  finish (q := 12) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (12 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x03
