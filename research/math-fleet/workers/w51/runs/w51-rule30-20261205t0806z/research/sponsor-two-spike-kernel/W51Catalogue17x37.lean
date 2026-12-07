module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x37
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨137439084544, 1792, 512, 0x138000080000042b830b80002688fdaa00003b21e47580001d97f36800002be9dc6b800017037e4a000023d94515800007e6d88800003e3b168b800007491b2a00000061cff5800018c5c8e80000245077eb80001b7caaca00000ddcf99580000ab5a80800002b799b0b80000a91c5aa0000348f3c7580003a5dab6800001063846b80001669764a00003a269d15800014458088000032442e8b80000bc7032a0000047b47f5800038b670e80000264bbfeb80000546f2ca0000367b819580003bb9400800001feec30b800002b5bdaa00002c4fa47580003ee5b368000037df9c6b8000221bbe4a00000b5885158000139c988800003b71d68b800037d6db2a00000c1c8ff58000250d08e800001443b7eb80000e376aca00001dc0399580003cd76808000002c35b0b8000017305aa00001d3afc75800024c06b6800002fe2446b800022f8364a0000325fdd15800004fac088000018c3ee8b8000067fc32a0000009107f5800032cf30e800003aac7feb80002e1db2ca00003d4fc19580000587800800001d32030b80000fb47daa00001aab647580002ac2736800002fe85c6b80001424fe4a0000306fc51580002a98588800002816968b800026819b2a000005294ff580000a2148e800002d07f7eb80002eaa2aca00000b8f799580003eec2808000036331b0b8000287145aa00001ca5bc75800024c02b6800003cdd046b80000bfcf64a0000123f1d15800000a7008800001415ae8b8000181d832a00002e1bc7f580000a45f0e800001a623feb800030ca72ca00001b6e01958000139ac008000037c7430b800005813daa00003639247580000d8c3368000020e81c6b80000cc23e4a00000c600515800038101888000034fc568b80001b1a5b2a000026b40ff58000361f88e800000fc437eb80001b57eaca00000fd5b995800014f8e80800000b1ddb0b8000382b85aa000032b27c7580001f77eb6800000940c46b80003f17b64a00002cda5d1580003b904088000023546e8b8000267f432a000011b387f58000353eb0e80000345fffeb800003e932ca00000ad24195800033ac0008000037c7830b8000057cfdaa00003c3de47580000b7bf3680000027ddc6b800033877e4a000023cd451580000d82d88800002d17168b80000b651b2a00000c1dcff580001fc1c8e8000030d477eb80001d78aaca00001b60f995800033b9a8080000199d9b0b8000049dc5aa000005a33c75800027a1ab680000008f846b80000365764a0000391a9d15800018b9808800001e182e8b80001fbb032a000020ff47f5800023aa70e8000036f7bfeb80002742f2ca00002dcf8195800029a54008000010c2c30b80002771bdaa00000fe3a47580003fe9b3680000323b9c6b800000afbe4a000005fc8515800015609888000034edd68b80003c9adb2a000031908ff580003bf908e800003a07b7eb80000b136aca0000302c39958000253b68080000047f5b0b80002e9f05aa00003adefc758000255c6b680000381e446b80003694364a00003fdbdd1580002e06c08800001507ee8b800016a3c32a00000c6507f5800009bb30e800000ac87feb80000039b2ca00001e5bc19580002f43800800003f9e030b800034507daa00003a9f647580003dd67368000022cc5c6b80000940fe4a0000321bc515800034dc5888000021ea968b80001de59b2a0000273d4ff5800013fd48e800002c1bf7eb800031662aca000009737995800019102808000013071b0b80002e6545aa000019f9bc7580003f642b6800001291046b80003e68f64a000018b31d1580001e0b0088000018f9ae8b800023a9832a00003d07c7f580003ad1f0e8000034e63feb8000146672ca00001aba0195800032a6c00800002f4b430b8000219d3daa000024fd247580000db0336800001b541c6b800039ee3e4a0000163c051580000fe4188800001910568b800014065b2a00000e500ff5800017db88e80000158837eb80001ae3eaca000027d9b99580000544e80800001919db0b8000096f85aa0000262e7c7580001e9beb6800003a5cc46b80003b93b64a00001bee5d1580000f2c408800003c686e8b800035db432a0000333f87f580002bb2b0e800001cb3ffeb800003bd32ca00001286419580000b2000080000318b830b80003d28fdaa00001641e47580000237f36800001049dc6b80000d637e4a000017b9451580001d46d8880000329b168b800019a91b2a00000981cff5800007a5c8e80000057077eb8000255caaca00002cfcf99580002955a808000033599b0b800013f1c5aa00001f6f3c75800008fdab6800001703846b80000609764a00001d469d15800005a58088000034642e8b80003627032a0000009b47f5800027d670e80000156bbfeb80000226f2ca0000021b819580001f5940080000158ec30b80000a15bdaa0000246fa47580002705b36800001d3f9c6b80003efbbe4a000029f8851580000ebc988800002e11d68b80002cb6db2a000000fc8ff58000202d08e800003963b7eb800016176aca000022e03995800011b76808000007e35b0b80003ed305aa0000039afc75800013e06b6800002802446b80000458364a00003b7fdd158000225ac088000027a3ee8b80001a9fc32a0000207107f5800005ef30e80000224c7feb800037bdb2ca00002aafc19580002067800800002dd2030b80000e147daa00003a4b6475800011a2736800002f085c6b80003684fe4a0000228fc515800009785888000025f6968b800002219b2a000027494ff58000358148e800000aa7f7eb8000028a2aca00001caf7995800009cc2808000003d31b0b80003c9145aa00002745bc7580001ee02b680000003d046b8000189cf64a00003f9f1d1580002907008800003b35ae8b80001f3d832a0000047bc7f5800038e5f0e800003d023feb8000076a72ca0000048e01958000007ac00800002a67430b800027613daa00002c99247580003aac3368000012081c6b800021a23e4a00003980051580000b30188800002edc568b80000aba5b2a00000c940ff5800003bf88e800001d6437eb80003bb7eaca000019f5b99580000d98e808000004fddb0b80002d8b85aa000036927c7580000a97eb6800003760c46b80000bb7b64a0000277a5d15800018b04088000009746e8b80000f5f432a00002c1387f58000279eb0e800000d7fffeb8000264932ca000038b2419580003e0c000800001e67830b8000091cfdaa000018dde4758000015bf3680000345ddc6b800037e77e4a00002e2d451580000f22d88800003977168b80003e051b2a00002afdcff580001a61c8e800002eb477eb800012d8aaca000029c0f99580001b59a8080000323d9b0b80001b7dc5aa00002d033c7580000301ab68000036af846b80001e45764a00001dfa9d1580002159808800002cb82e8b8000029b032a00001a5f47f58000310a70e800003dd7bfeb800002e2f2ca0000096f819580001045400800002922c30b80002e91bdaa00001043a47580002709b3680000275b9c6b80003d4fbe4a00003edc851580000c0098880000034dd68b80003c7adb2a000005308ff5800006d908e800002827b7eb800019336aca00001ecc399580000c9b68080000059f5b0b8000317f05aa0000387efc7580001e7c6b680000323e446b80001d34364a00001d3bdd1580000126c08800000127ee8b80003983c32a000018c507f58000101b30e8000013287feb80003819b2ca000001bbc19580002be38008000003be030b80003b307daa00003bff6475800019b673680000352c5c6b80001b20fe4a0000277bc515800008fc58880000264a968b80000ec59b2a00001a5d4ff58000045d48e80000167bf7eb80002dc62aca00003c137995800025702808000037e71b0b8000100545aa00002199bc75800026042b6800001231046b80003ac8f64a000016531d1580001a6b008800000e19ae8b80003689832a000018e7c7f580001571f0e800001ec63feb80000a4672ca00002ada0195800002c6c00800002b2b430b80003f7d3daa000029dd2475800037903368000030341c6b8000118e3e4a0000015c0515800038441888000008f0568b800000665b2a000022f00ff580003dbb88e80000186837eb80001a43eaca00002bf9b99580003764e808000034f9db0b80002d4f85aa000025ce7c75800001bbeb680000373cc46b80002db3b64a0000250e5d15800004cc408800002b086e8b80002a3b432a0000129f87f580002e12b0e8000009d3ffeb8000095d32ca000008e641958000008000080000⟩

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
                                    (tape_leaf tape sound 37 51784 131072 37 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 37 117320 131072 35 (by decide) (by decide +kernel)))))
                              (branch (a := 10824) (p := 16384)
                                (tape_leaf tape sound 37 10824 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 27208) (p := 32768)
                                  (branch (a := 27208) (p := 65536)
                                    (tape_leaf tape sound 37 27208 131072 37 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 37 92744 131072 35 (by decide) (by decide +kernel)))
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
    ∃ d, d≤37 ∧ gstep (tr (row n 137439084544)) (cut n+d)=false :=
  finish (q := 137439084544) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(37+1) = (137439084544 : Nat) % 2^(37+1)) :
    ∃ d, d≤37 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x37
