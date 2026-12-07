module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨65536, 28, 256, 0x12641a74000029952d41e4f8370178165c7005b28cb048680a334c94dc402722f88552b816138d76cf303fabd05c1328123b20681b0034e23d15edf81089307a11700ffe7ad8c36823d7e9b741403e0b700367b80023ae953c3004da5f05a8282b81703f980011d29f8a0cf808027330047009c105a010680ac095aca440212dcbf0fab83ff5a6995730325af72d1b280dcbf47ae30038f1d66495f81c34f614f97001daef09db682d65596e29400a9bb4adcfb83d7b91b104303b9af083f028038b1d55c0002dd36fed24f81ab14f8c1c701ebe632d88680a5c74b71c400417c8cf92b80112b8c28f302f109fac53280be741205b002d72266f2df80f26372b51701ac769c1836803ef5cac81401434731ea7b8272ed177fc300dc2a4356828194c339b5800070d2628ccf82a60e4a94470198cf5df50680c09f593e4400e46c8f5bab81ff3e92717300e726c275b281e242113230022dd55cd55f819958c81397037558de19b68025c8c58e9403e123be00fb81f8a9278c4302457c070302821de3a3780002d4e36fa64f804426117dc703956b0b4c8682a07a38f5c4028aa553cd2b83932373f4f30218feec793283bc9168f9b00058ae7546df80a4be27b9170096a46ab43682f269449c140272f8e63e7b81342b3d5bc3014e7f96528281d4dd0fe1800169c274f8cf8227f69df84702415e9a1906837a7b621244006124fdf7ab8227d67eed730010eef6a9b28072950326300206482dc15f82f504b8279703b9b504d5b6808b7a25ba9400389b08e4fb82a2740a8843034ed79c970282585e06640001558977ea4f8216092f79c70386777770868298d70c69c4004c917b812b82103c4b70f3026daa46fd3280f5679b3db002a632898adf8282797e0d1700d715d50036837b49088014023a6a6a227b8142e91317c30288a072fe8280182b330d8001a47f7d54cf81af60318c470341bf956d0682daefc2e6440230b6cd23ab8144e8ec697302cd37884db2802f27cdfa3000fbadb61d5f81e675bc9b9701bda28771b680fc3043f69400f4e7d0f8fb81013cb5144303bbdebfcb02809f84c0600001de5b6cbe4f82dca7a645c7016d512ee48680d41f1cedc4022284c3b52b8375ff830cf30345e7fa6132832e3cc7a1b000be27803edf82456238c117017301f22c3680946fb05414004a65d1967b81abd91eb3c30151c452fa82805a4203d98001bee208c0cf808450f0a0470111af7aa10681862bd8aa44022a855cefab80f5c7e8b5730059148071b2839b7b7a8e30021fcf89a95f81b0a57e6f9703b5ee97bdb683db12cbc294030d1203bcfb831158b2b043030aa46b1f028270f8a03c0002900055f24f80c111a7e1c7006000b67886804f05be91c40250cf45592b83fb21c688f300610e05e53283c59fb0e5b00020488a52df82635c3c95170036041c783680a209be6814006721324a7b804a63679fc301e88dc2f682802b5e97958002f7cf122ccf83bd2f3f744703a336d0d506820a74bf9e4400199c6f7bab8207dae11173003dcb8215b28041c440923003aaa5f0f55f83cf341af3970280349b79b682cdc9536e94010f3fe2e0fb812ef91dac4303fd9de9230281c78f1a980001ea7de1464f832d0758ddc7002040a56c8681850189d5c4033de1d32d2b82495948d4f3010326a9d932821f5e7bd9b003be2a92e6df838b652099170012eb0c943680e82889bc1401369dd79e7b83db02ea7bc3006a157232828373aad98180034d6dadd8cf823a84b29847021ddaef790683a384c0b2440227d5c317ab83d70b834d730370d438c9b2837dee1b463003f3ac9b615f80c33a1c07970246955e75b681777a6c5a940260c88244fb83eefe27684302aae8b4f70281a2521f8400012844d64a4f8370d7f299c7014e9e5b5086814e08dd49c401bc6d42e12b813bedabd0f30270fbfc1d3280fb5d419db001cc3934aadf804b28e82d1703dec7932036803d6cc8601402350408c27b83296665f7c3018163205e82803bc5b9ad8001147e5874cf81301a606c4700a9d8084d0681c0b1d3464400161ef9c3ab82266328497300aebbf9adb28373f0d95a300092153d3d5f8109ab27bb970278c904d1b6813607bf1694027fcae798fb800986f53443022bc0dbeb028000000040000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 17 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 17 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 17 72 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 584 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 17 104 1024 17 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 17 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 17 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 17 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 10 16 3 (by decide) (by decide +kernel)))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 65536)) (cut n+d)=false :=
  finish (q := 65536) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (65536 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue16
