module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x22
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4325376, 3584, 512, 0x4000108000013635eaa00002454c4680000394fbb4a000034fd7f8800000e961a2a00000f7a71e800000cfb15ca00003f37f10800000f876eaa00001678746800000f9c4b4a000038496f880000018eca2a00003386c1e800003a5345ca000020a541080000137a9eaa00002176046800003244fb4a00002e1cbf88000025985a2a000011f031e80000247dd5ca00002b32310800003f982eaa000021dab4680000148e0b4a00001eb22f880000145e0a2a00000f1401e800002b7105ca0000331901080000009a5eaa0000038bc46800001124bb4a000038c27f88000039f91a2a00003df971e80000377015ca00000c64f108000019346eaa00001d9b7468000015a74b4a000014f46f8800000c15ca2a000003f9c1e80000186a45ca000005f0410800003b2f9eaa00001b47046800003a8dfb4a0000077dbf8800001a055a2a0000384131e8000038aad5ca0000299f310800001ef92eaa00003fafb46800001f4d0b4a000024a32f88000029c30a2a00003fa701e80000296805ca0000369a010800003ae55eaa000026dec4680000067dbb4a00003b5f7f88000016301a2a0000045471e8000026dd15ca00002c35f108000007556eaa000037527468000025de4b4a000003fb6f8800003798ca2a00003274c1e800000fad45ca000030e34108000015009eaa000003ac046800002b12fb4a00002e72bf8800002c925a2a0000117231e8000007cfd5ca000036e43108000019762eaa000015c8b468000030340b4a000005b82f8800000c400a2a0000150a01e800001d2f05ca0000130b0108000017dc5eaa00003b89c468000017aebb4a00003ff07f8800003f671a2a00001a8771e800002c6615ca00001feef1080000115e6eaa00003b91746800001b2d4b4a000021166f880000072bca2a00000cebc1e80000005c45ca00000b1e4108000037a59eaa0000278d04680000243bfb4a00002913bf88000014e75a2a00000c4b31e800000c30d5ca00002089310800000c3f2eaa00000cb5b46800001fdf0b4a000025512f880000164d0a2a0000352101e80000092e05ca000039a0010800002f435eaa00003234c4680000106fbb4a000038dd7f88000033b61a2a0000221a71e80000335b15ca00001017f108000030a76eaa000003d874680000033c4b4a00003aa96f88000031aeca2a00001166c1e8000025f345ca00002a85410800002f9a9eaa000002d60468000024e4fb4a00000bfcbf8800001db85a2a0000339031e800002a5dd5ca00001252310800003b782eaa000017fab468000003ee0b4a000032d22f88000038fe0a2a00001a3401e80000119105ca0000377901080000177a5eaa000013ebc46800000044bb4a00003b227f88000005191a2a0000081971e800002fd015ca00003584f10800002c146eaa000032bb7468000006474b4a00003f946f8800003b75ca2a00002099c1e8000004ca45ca00003c90410800003e8f9eaa00003fa704680000262dfb4a00002c1dbf8800002a255a2a00000d6131e80000320ad5ca000016ff310800003d192eaa0000148fb468000019ad0b4a000004832f88000033e30a2a00000f0701e800003c8805ca000020ba010800000b855eaa0000357ec468000038ddbb4a00002a3f7f88000031d01a2a000021f471e8000008bd15ca000012d5f108000012f56eaa000015b27468000018be4b4a000009db6f8800000af8ca2a00000594c1e8000013cd45ca00000a43410800000da09eaa00002a8c046800002af2fb4a00000992bf8800000d325a2a0000125231e8000032efd5ca00002c04310800002a962eaa000026a8b468000011940b4a000027982f8800002fa00a2a00002a6a01e80000374f05ca00002bab0108000027fc5eaa00001ee9c468000022cebb4a00003a107f88000036071a2a0000266771e80000390615ca00000ccef108000012be6eaa000026f1746800001f8d4b4a00002b766f8800003c0bca2a0000368bc1e800002ebc45ca000029be410800003ac59eaa0000076d04680000271bfb4a00001133bf88000007875a2a00003fab31e800001dd0d5ca0000016931080000021f2eaa00002915b4680000387f0b4a000016712f880000312d0a2a00001c4101e80000314e05ca000015400108000014235eaa00003894c4680000338fbb4a000021bd7f8800002cd61a2a00000a3a71e800003abb15ca000020f7f108000037c76eaa00003b3874680000395c4b4a00000b896f88000006ceca2a00001646c1e800003f9345ca00003be541080000203a9eaa00003736046800003504fb4a0000245cbf88000000d85a2a00001a3031e800002ebdd5ca000011f23108000027582eaa00001c1ab468000010ce0b4a00000c722f880000259e0a2a00001e5401e800000cb105ca000010590108000012da5eaa00002dcbc468000001e4bb4a000006827f8800002e391a2a000027b971e8000026b015ca00002b24f108000015746eaa0000255b7468000035674b4a000030346f8800002355ca2a000031b9c1e8000023aa45ca00000a3041080000186f9eaa000022070468000038cdfb4a00003fbdbf8800000ec55a2a00002b8131e800003b6ad5ca000005df3108000005392eaa00000fefb4680000340d0b4a000024632f88000018030a2a00003e6701e8000021a805ca00001b5a0108000036a55eaa0000111ec468000021bdbb4a00003f9f7f88000017701a2a0000261471e80000149d15ca00002af5f108000015156eaa00001712746800001a1e4b4a000025bb6f8800002f58ca2a00003934c1e800002ced45ca000010a3410800001cc09eaa00001f6c046800003752fb4a000010b2bf88000017d25a2a00003b3231e80000380fd5ca00000b24310800001fb62eaa00002a88b468000010740b4a000001f82f88000020000a2a00001a4a01e80000356f05ca000033cb01080000171c5eaa00001749c46800003ceebb4a000026307f88000010a71a2a00003a4771e80000262615ca0000012ef1080000221e6eaa000007d174680000106d4b4a000001d66f88000039ebca2a000014abc1e80000199c45ca00003fde4108000032659eaa00003fcd04680000297bfb4a000033d3bf88000025275a2a00001b8b31e800001970d5ca0000014931080000037f2eaa00001bf5b4680000021f0b4a000039912f880000240d0a2a000006e101e800003cee05ca00003be0010800002f035eaa00003df4c46800000cafbb4a0000139d7f88000009f61a2a0000275a71e80000021b15ca00000ad7f108000001e76eaa000010987468000023fc4b4a000025696f88000003eeca2a000034a6c1e80000063345ca000017c5410800001dda9eaa000026960468000027a4fb4a000031bcbf8800003bf85a2a0000055031e80000109dd5ca00000192310800001ab82eaa00003c3ab468000004ae0b4a000006122f880000333e0a2a0000257401e80000055105ca00002a3901080000313a5eaa000035abc46800001b84bb4a000013627f88000027d91a2a00001c5971e800003b1015ca000021c4f108000020546eaa0000357b7468000016874b4a000001546f8800002635ca2a00003ed9c1e800002f0a45ca00000c504108000038cf9eaa000026e704680000136dfb4a000007ddbf8800000be55a2a000023a131e8000018cad5ca00003dbf3108000010d92eaa000038cfb468000013ed0b4a000027432f8800002e230a2a000024c701e800003d4805ca0000077a010800003bc55eaa000030bec46800001c1dbb4a00001eff7f88000023901a2a000008b471e800001ffd15ca00002415f10800000fb56eaa000018f274680000347e4b4a00003b9b6f8800002038ca2a00001dd4c1e800001a8d45ca000001034108000002609eaa0000074c0468000023b2fb4a00003f52bf8800001e725a2a00001c1231e800002b2fd5ca00001ec43108000035562eaa000034e8b46800002fd40b4a000000d82f8800001be00a2a00001b2a01e800001c0f05ca0000246b01080000383c5eaa00000c29c4680000268ebb4a000002d07f8800002bc71a2a00003da771e80000164615ca00002e0ef10800000cfe6eaa000001b1746800000bcd4b4a00003eb66f88000010cbca2a000026cbc1e80000127c45ca00003c7e4108000025059eaa0000072d04680000285bfb4a00002ef3bf88000003475a2a00000c6b31e800000990d5ca000005a931080000215f2eaa00002655b468000016bf0b4a000025b12f880000126d0a2a0000348101e80000388e05ca0000000001080000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 37 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 37 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 37 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 37 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (branch (a := 584) (p := 2048)
                          (tape_leaf tape sound 37 584 4096 21 (by decide) (by decide +kernel))
                          (branch (a := 2632) (p := 4096)
                            (branch (a := 2632) (p := 8192)
                              (branch (a := 2632) (p := 16384)
                                (branch (a := 2632) (p := 32768)
                                  (tape_leaf tape sound 37 2632 65536 33 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 37 35400 65536 31 (by decide) (by decide +kernel)))
                                (tape_leaf tape sound 37 19016 32768 30 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 37 10824 16384 29 (by decide) (by decide +kernel)))
                            (branch (a := 6728) (p := 8192)
                              (branch (a := 6728) (p := 16384)
                                (branch (a := 6728) (p := 32768)
                                  (tape_leaf tape sound 37 6728 65536 32 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 37 39496 65536 31 (by decide) (by decide +kernel)))
                                (branch (a := 23112) (p := 32768)
                                  (branch (a := 23112) (p := 65536)
                                    (tape_leaf tape sound 37 23112 131072 35 (by decide) (by decide +kernel))
                                    (branch (a := 88648) (p := 131072)
                                      (tape_leaf tape sound 37 88648 262144 37 (by decide) (by decide +kernel))
                                      (tape_leaf tape sound 37 219720 262144 37 (by decide) (by decide +kernel))))
                                  (tape_leaf tape sound 37 55880 65536 31 (by decide) (by decide +kernel))))
                              (tape_leaf tape sound 37 14920 16384 28 (by decide) (by decide +kernel)))))
                        (tape_leaf tape sound 37 1608 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 37 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 37 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 37 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 37 104 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 37 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 37 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 37 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 37 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 37 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 37 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 37 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 37 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 37 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 37 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 37 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 37 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 37 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 37 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 37 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤37 ∧ gstep (tr (row n 4325376)) (cut n+d)=false :=
  finish (q := 4325376) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(37+1) = (4325376 : Nat) % 2^(37+1)) :
    ∃ d, d≤37 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x22
