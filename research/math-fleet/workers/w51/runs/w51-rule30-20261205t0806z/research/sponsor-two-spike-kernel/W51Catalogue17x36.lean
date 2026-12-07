module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x36
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨68719607808, 1792, 512, 0x3c400008000017eb830b80000a48fdaa00000761e475800025d7f36800000da9dc6b80003bc37e4a00000519451580000726d88800000bfb168b80001a091b2a00000ea1cff580000d05c8e80000079077eb8000113caaca0000001cf99580002275a80800001f399b0b80002d51c5aa0000274f3c758000281dab68000008a3846b800028a9764a00001ce69d1580000e058088000037842e8b80000907032a0000083b47f5800027f670e800002d0bbfeb80003606f2ca00003c3b81958000277940080000392ec30b800020f5bdaa0000030fa47580002525b3680000319f9c6b8000245bbe4a00003e1885158000215c988800000e31d68b80000716db2a00003bdc8ff580002b4d08e800002d83b7eb800019776aca000004803995800033976808000006835b0b8000313305aa000007fafc7580000e806b6800000122446b80001538364a0000119fdd1580002e3ac08800002383ee8b8000363fc32a0000195107f58000358f30e80000286c7feb80002a5db2ca00003e0fc19580001e478008000008f2030b800006747daa000018eb6475800035827368000024a85c6b80002164fe4a00001cafc51580001158588800003556968b800008419b2a000025e94ff5800001e148e8000022c7f7eb8000196a2aca00003c4f799580000dac2808000024731b0b80001ab145aa000037e5bc75800017002b6800001a9d046b80002a3cf64a000015ff1d1580000e67008800000455ae8b800010dd832a00000f5bc7f580001205f0e8000030223feb8000250a72ca0000372e01958000355ac00800001407430b800022c13daa00002c79247580001a4c336800003da81c6b80003f023e4a000015a00515800005d01888000038bc568b8000005a5b2a00000b740ff58000395f88e800002d0437eb80000597eaca00002c95b99580000e38e80800002fdddb0b80000feb85aa00003af27c7580003337eb6800003700c46b80001a57b64a00002f9a5d15800023d04088000025946e8b8000323f432a0000367387f58000327eb0e80000249fffeb8000052932ca0000141241958000146c000800001b87830b80003c3cfdaa000017fde475800035bbf36800002abddc6b800039c77e4a0000290d451580000142d88800003757168b80002e251b2a0000155dcff580003581c8e80000161477eb80001738aaca00001ba0f99580003679a8080000335d9b0b800034ddc5aa000006e33c75800000e1ab6800002ecf846b80000a25764a0000165a9d1580000ff98088000035582e8b80001a7b032a000005bf47f5800028ea70e8000012b7bfeb80003e82f2ca0000068f819580000165400800003c82c30b80001e31bdaa000003a3a47580000b29b368000033fb9c6b80000befbe4a000026bc8515800012a0988800002a2dd68b800006dadb2a00000f508ff580003fb908e8000021c7b7eb800018d36aca000007ec3995800036fb680800000f3f5b0b800020df05aa0000061efc7580003d9c6b6800002f5e446b800033d4364a0000169bdd1580003ac6c08800003647ee8b80001a63c32a000027a507f5800023fb30e800003f087feb80001379b2ca0000159bc195800035838008000039de030b80000d907daa00002bdf647580003b1673680000120c5c6b80003680fe4a00001bdbc5158000359c58880000282a968b800016a59b2a0000387d4ff58000203d48e8000018dbf7eb800000a62aca000011337995800007502808000029471b0b80003c2545aa00000239bc75800033a42b68000023d1046b80000128f64a000001f31d15800016cb008800002fb9ae8b80003b69832a00000747c7f580002f11f0e8000038263feb80003fa672ca0000117a0195800019e6c0080000350b430b800019dd3daa000010bd247580003070336800000b141c6b800019ae3e4a000030fc051580003fa4188800000650568b800008465b2a00003d100ff580001c9b88e80000294837eb80002f23eaca00001b19b99580002b84e808000027d9db0b80001b2f85aa00002f6e7c7580002c5beb6800001b9cc46b80002b53b64a0000242e5d1580003e6c4088000013286e8b8000031b432a00001a7f87f5800001f2b0e800003df3ffeb800024fd32ca00003cc64195800024600008000036cb830b80003c68fdaa00002381e475800007f7f36800001b89dc6b80003e237e4a00003ff9451580002106d888000021db168b800010691b2a00001cc1cff5800015e5c8e80000053077eb8000319caaca00000dbcf99580003715a808000028999b0b80000bb1c5aa00002a2f3c758000043dab6800003b43846b80001249764a000001069d15800031658088000033242e8b80001467032a00003c5b47f580001c1670e8000026abbfeb800006e6f2ca000023db819580003f194008000028cec30b800006d5bdaa000020afa47580001a45b36800002bff9c6b8000083bbe4a000022388515800027fc988800003fd1d68b800018f6db2a000005bc8ff5800021ed08e800001f23b7eb800038d76aca00002f20399580002477680800003b235b0b8000081305aa000032dafc75800034206b6800002642446b80001718364a0000043fdd1580000b1ac08800003463ee8b8000225fc32a00003e3107f58000002f30e80000070c7feb8000207db2ca0000166fc19580003b27800800003092030b800018547daa0000398b647580000f627368000004c85c6b80000644fe4a00003acfc51580000d38588800002036968b800018619b2a000011094ff5800002c148e800003ee7f7eb80001fca2aca000019ef799580000f0c2808000021131b0b80001ad145aa00001385bc75800016a02b68000024fd046b800002dcf64a00001ddf1d15800004470088000003f5ae8b80002b7d832a000016bbc7f580000b25f0e8000022c23feb80000c2a72ca0000104e01958000173ac00800001a27430b800031a13daa00002b592475800012ec3368000026c81c6b800026e23e4a000033c0051580002b7018880000151c568b8000367a5b2a00001fd40ff58000077f88e80000102437eb800032f7eaca00001735b99580000bd8e80800002fbddb0b800024cb85aa000037527c7580002757eb68000014a0c46b80001577b64a00001aba5d1580000570408800002d346e8b80000e9f432a0000095387f58000205eb0e800002b3fffeb8000390932ca00002bf2419580000f4c0008000001a7830b800029dcfdaa00001c9de47580002c1bf36800001d1ddc6b800026277e4a0000096d451580003362d88800000cb7168b800011c51b2a0000193dcff580000da1c8e800003bf477eb80003018aaca00001780f99580003819a8080000137d9b0b80001ebdc5aa00001cc33c75800032c1ab6800001a6f846b80000485764a0000293a9d1580002899808800002d782e8b800025db032a0000269f47f5800018ca70e800003a17bfeb800001a2f2ca00003baf8195800027054008000001e2c30b80000a51bdaa00000c83a47580002d49b3680000311b9c6b8000138fbe4a0000331c851580002440988800000b0dd68b800021badb2a000005708ff580003d1908e800001a67b7eb80000c736aca0000148c399580000fdb680800000e5f5b0b80003bbf05aa00001c3efc7580002f3c6b68000011fe446b80001cf4364a00001dfbdd1580003366c088000004e7ee8b800032c3c32a00000b8507f5800007db30e8000009687feb800026d9b2ca00003dfbc19580001ba380080000047e030b800022707daa00000e3f647580001ef6736800002d6c5c6b80000b60fe4a0000223bc5158000143c588800001f0a968b800034059b2a00002c9d4ff58000321d48e80000193bf7eb80002b862aca00003ed37995800026b0280800000e271b0b800035c545aa00000ed9bc7580002c442b68000012f1046b80001408f64a00003a931d158000012b0088000006d9ae8b800033c9832a00003927c7f580002e31f0e800002f863feb80001d0672ca0000159a019580000106c00800000eeb430b800016bd3daa0000231d2475800030d0336800001ff41c6b8000274e3e4a00003a1c051580002184188800002930568b80000aa65b2a000015300ff58000117b88e80000162837eb80001403eaca00000db9b99580001324e808000010b9db0b8000278f85aa00000a0e7c75800019fbeb680000267cc46b800005f3b64a0000384e5d1580001a0c4088000020c86e8b8000157b432a0000045f87f5800011d2b0e800002213ffeb80003b9d32ca00002a2641958000004000080000⟩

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
                                    (tape_leaf tape sound 37 27208 131072 36 (by decide) (by decide +kernel))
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
    ∃ d, d≤37 ∧ gstep (tr (row n 68719607808)) (cut n+d)=false :=
  finish (q := 68719607808) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(37+1) = (68719607808 : Nat) % 2^(37+1)) :
    ∃ d, d≤37 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x36
