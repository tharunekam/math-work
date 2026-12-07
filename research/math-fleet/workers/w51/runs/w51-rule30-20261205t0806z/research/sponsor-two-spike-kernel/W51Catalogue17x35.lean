module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x35
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨34359869440, 1792, 512, 0x112000080000178b830b80001328fdaa00001041e47580001437f36800001e49dc6b80002f637e4a000025b9451580000746d88800002c9b168b80002fa91b2a00000f81cff580001da5c8e800003f7077eb80002f5caaca000012fcf99580000355a808000001599b0b800015f1c5aa0000196f3c7580003efdab6800003d03846b80001809764a00002b469d15800017a58088000022642e8b80002027032a00003e9b47f580001dd670e80000036bbfeb80003026f2ca0000101b81958000215940080000138ec30b80001015bdaa00003e6fa47580001505b36800000b3f9c6b800018fbbe4a000037f88515800018bc988800003c11d68b800022b6db2a000002fc8ff580003a2d08e800000f63b7eb800020176aca00001ce0399580000fb76808000039e35b0b800028d305aa0000319afc7580000de06b6800000a02446b80000658364a00000d7fdd158000245ac088000025a3ee8b8000289fc32a0000127107f5800027ef30e80000384c7feb800009bdb2ca00000cafc195800026678008000007d2030b800034147daa0000344b6475800033a2736800003d085c6b80000484fe4a0000008fc51580001778588800001ff6968b800004219b2a000031494ff58000078148e8000000a7f7eb80000c8a2aca000012af7995800003cc2808000011d31b0b80002e9145aa00002545bc75800020e02b680000163d046b80000e9cf64a0000219f1d1580000b07008800002935ae8b80002d3d832a0000227bc7f580003ae5f0e800002f023feb8000016a72ca00000e8e01958000127ac00800000467430b80001d613daa000026992475800014ac3368000030081c6b800013a23e4a00003f80051580000530188800002cdc568b80001cba5b2a000022940ff5800039bf88e800003f6437eb80001db7eaca00003bf5b99580003b98e80800000efddb0b80003f8b85aa000008927c7580002497eb6800000960c46b800005b7b64a0000357a5d1580001ab0408800002b746e8b80003d5f432a00000e1387f58000019eb0e800002b7fffeb8000144932ca00002ab2419580002c0c000800000867830b80002f1cfdaa000032dde47580003b5bf36800001a5ddc6b80003de77e4a00002c2d451580001d22d88800002f77168b800000051b2a000010fdcff580002861c8e8000004b477eb80000cd8aaca00001fc0f99580000d59a80800001c3d9b0b8000197dc5aa000013033c7580001501ab68000020af846b80000c45764a000003fa9d1580002759808800002ab82e8b80001c9b032a0000345f47f58000270a70e8000027d7bfeb800010e2f2ca00003f6f819580001e45400800000b22c30b80001091bdaa00002243a47580001909b36800003d5b9c6b80003f4fbe4a00003cdc851580001a0098880000214dd68b80000e7adb2a00001b308ff5800020d908e800000627b7eb800027336aca000004cc399580001a9b68080000379f5b0b80002b7f05aa0000167efc758000287c6b6800001c3e446b80000b34364a00003f3bdd1580000b26c08800002b27ee8b80002383c32a00001ec507f58000361b30e8000015287feb80000619b2ca000003bbc195800011e38008000035be030b800029307daa000035ff647580001bb673680000132c5c6b80000920fe4a0000097bc515800006fc58880000344a968b800038c59b2a0000045d4ff58000165d48e80000087bf7eb800003c62aca00002e137995800017702808000015e71b0b80003e0545aa00000b99bc75800038042b6800000031046b800004c8f64a000024531d1580001c6b008800003419ae8b80002889832a000006e7c7f580002b71f0e8000000c63feb8000144672ca00001cda0195800008c6c0080000352b430b8000117d3daa00001fdd247580003d903368000012341c6b8000378e3e4a0000175c051580003a44188800003af0568b80003e665b2a000014f00ff5800033bb88e80000026837eb80003443eaca000025f9b99580001d64e808000032f9db0b80002f4f85aa00003fce7c75800013bbeb680000313cc46b80003bb3b64a00002b0e5d15800006cc4088000015086e8b8000283b432a0000289f87f580000412b0e8000023d3ffeb80001f5d32ca00000ee6419580002a80000800002f2b830b80003d88fdaa00002221e47580000297f36800001ce9dc6b800034037e4a000032d94515800002e6d8880000193b168b800000491b2a00002961cff580000fc5c8e80000335077eb80000e7caaca000010dcf995800031b5a808000038799b0b80000191c5aa00003b8f3c7580001b5dab6800003563846b80001b69764a00001b269d15800029458088000021442e8b800014c7032a0000357b47f5800027b670e80000074bbfeb80000646f2ca0000177b8195800016b94008000004eec30b800001b5bdaa00003d4fa475800011e5b368000026df9c6b8000091bbe4a0000325885158000129c988800000471d68b80000ad6db2a0000311c8ff580000a0d08e800000d43b7eb800013376aca00002cc03995800021d76808000033c35b0b8000387305aa0000283afc75800007c06b6800003ee2446b80000bf8364a00002d5fdd15800023fac08800003bc3ee8b80000f7fc32a0000139107f5800003cf30e800002bac7feb80000f1db2ca0000184fc19580003287800800001432030b800006b47daa00000bab6475800025c2736800003ee85c6b80000d24fe4a0000396fc51580003798588800003d16968b800013819b2a000032294ff58000392148e800002007f7eb800031aa2aca0000048f7995800013ec280800001d331b0b8000017145aa00000ba5bc75800001c02b68000031dd046b800018fcf64a0000133f1d1580003da7008800003915ae8b8000251d832a00003f1bc7f580001f45f0e8000039623feb800029ca72ca00003a6e01958000389ac008000016c7430b80000c813daa00000939247580002e8c3368000003e81c6b800035c23e4a00000b60051580003110188800002bfc568b80000e1a5b2a000009b40ff58000211f88e800001ac437eb80000257eaca000018d5b99580000ff8e8080000381ddb0b80001d2b85aa000015b27c7580000e77eb6800003a40c46b80002217b64a000037da5d1580000a904088000010546e8b80000d7f432a00000cb387f58000343eb0e80000295fffeb800006e932ca00000bd24195800026ac0008000016c7830b8000107cfdaa00000b3de4758000087bf36800002b7ddc6b80003c877e4a000002cd451580000682d88800000a17168b80000c651b2a0000271dcff580002ec1c8e8000013d477eb80001878aaca00000060f99580000eb9a8080000289d9b0b8000399dc5aa000034a33c7580002ca1ab6800003b8f846b80001a65764a0000101a9d15800005b9808800003d182e8b80000abb032a00002bff47f5800034aa70e8000023f7bfeb80003642f2ca000026cf8195800036a54008000029c2c30b80003471bdaa000002e3a47580001ce9b36800002f3b9c6b800031afbe4a000008fc851580000a609888000017edd68b8000079adb2a000034908ff5800012f908e800001b07b7eb80002a136aca00001b2c39958000083b680800002b7f5b0b80003d9f05aa00001fdefc7580003a5c6b680000371e446b80002394364a00002adbdd1580001706c08800003607ee8b80001fa3c32a0000376507f580002abb30e8000011c87feb80002939b2ca0000095bc19580002a43800800002e9e030b800027507daa00002b9f647580003cd6736800003bcc5c6b80001440fe4a0000371bc515800019dc5888000008ea968b800000e59b2a00003a3d4ff5800016fd48e800000d1bf7eb80002e662aca00002a73799580003a102808000036071b0b80001d6545aa000014f9bc75800028642b6800003791046b80002168f64a00000bb31d1580003b0b0088000013f9ae8b800010a9832a00000e07c7f5800019d1f0e800003fe63feb8000056672ca000025ba0195800033a6c00800003a4b430b8000229d3daa00002ffd2475800024b03368000032541c6b800030ee3e4a0000073c051580003ee4188800002a10568b80002b065b2a000013500ff5800012db88e800001e8837eb800023e3eaca000022d9b99580000444e80800002819db0b80003c6f85aa00000b2e7c758000359beb680000295cc46b80002293b64a00002cee5d158000122c4088000031686e8b80000edb432a0000243f87f5800032b2b0e8000029b3ffeb800034bd32ca0000038641958000002000080000⟩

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
                                (tape_leaf tape sound 37 2632 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 19016) (p := 32768)
                                  (tape_leaf tape sound 37 19016 65536 33 (by decide) (by decide +kernel))
                                  (branch (a := 51784) (p := 65536)
                                    (tape_leaf tape sound 37 51784 131072 35 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 37 117320 131072 37 (by decide) (by decide +kernel)))))
                              (branch (a := 10824) (p := 16384)
                                (tape_leaf tape sound 37 10824 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 27208) (p := 32768)
                                  (branch (a := 27208) (p := 65536)
                                    (tape_leaf tape sound 37 27208 131072 35 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 37 92744 131072 37 (by decide) (by decide +kernel)))
                                  (tape_leaf tape sound 37 59976 65536 32 (by decide) (by decide +kernel)))))
                            (tape_leaf tape sound 37 6728 8192 25 (by decide) (by decide +kernel))))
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
    ∃ d, d≤37 ∧ gstep (tr (row n 34359869440)) (cut n+d)=false :=
  finish (q := 34359869440) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(37+1) = (34359869440 : Nat) % 2^(37+1)) :
    ∃ d, d≤37 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x35
