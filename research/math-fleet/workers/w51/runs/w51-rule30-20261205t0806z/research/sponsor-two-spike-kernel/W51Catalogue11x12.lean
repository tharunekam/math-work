module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue11x12
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨6144, 28, 128, 0x7522dac6000229fe33b44f82d59e0e83c7028969c412868283314d5bc4007d2abb3b2b836baa939af303ab24f9bb32833d12e123b002072abb5cdf835499b66717022adbb8fa368366329bc2140111443c587b83b2983a25c300ed258fcc8281a19ef8af8001f1917fd6cf82ea15d90247003c63476f06820ea6e4704403cb17c951ab806f8eee3373025f154363b281081bf5903001a06bf82f5f8126d401699701d593660bb683216b548894037d45b70afb8151df084643012902c8150282b4dac4fa000163f723184f80ae2e9657c702fa13ef2e86813adfaad7c40037a739072b83d4e5cf7ef301094079bf3282c9a5cc77b0018891c430df82dfac5233170278e1819e3683798e9b6e1400e062d1147b81ad258139c302f066f410828391c72603800203e67cdacf8194167d3647027a694dab06814a1c9654440183e8b895ab81b9d0c8977302866bf437b283ec78c06c30034f3cbd635f826d69841597023d6b887fb683ea5299d49401170e0e76fb835ce0b7ba4300274ed9390283ab910f6e0003924f22cc4f82c9c9943bc70176ea7b5a8681c8264043c4014dfeea832b83109e59c2f300c2b47713328078ef320bb0007662b9d4df81d997be4f170027959fd23680acb28e9a1402bfbc90c07b829240209dc30094000a6482824546dc7780017a0ebf1ecf8174e11e0a47010ff8d0170683291097f844001074be79ab83e993192b7303f55566fbb280f6ac6de830031471d9e75f816fa77021970313af34e3b6801a673630940221cab5c2fb81c7c0112e4300dd8195dd02806fdbe32200009f85db704f829645a67fc7000ec659b68681b4fe45ffc402c34c7a4f2b82432248d6f30371a322673283fc7ccf0fb002a1f9f808df81064f5eab1700968f966636813254fca61403c02ef7bc7b83751e9911c30265d11d288281931a23ab80020e2a3fc2cf81ad8c0e8e47039c3727a30683f27357cc44035b67f92dab8152b4d6df73029b9297bfb28251e966a43001639980fb5f80ec9b6fcd97035b796807b68232fbd0dc94026c4e85aefb80162a768243036ad2d541028000000006000⟩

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
                (tape_leaf tape sound 15 8 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 72 128 11 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 15 40 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 104 128 11 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 15 24 128 9 (by decide) (by decide +kernel))
                (branch (a := 88) (p := 128)
                  (tape_leaf tape sound 15 88 256 12 (by decide) (by decide +kernel))
                  (branch (a := 216) (p := 256)
                    (tape_leaf tape sound 15 216 512 15 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 15 472 512 13 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤15 ∧ gstep (tr (row n 6144)) (cut n+d)=false :=
  finish (q := 6144) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (6144 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue11x12
