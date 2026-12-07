module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x22
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4198400, 896, 512, 0x360a810040003603d42c00003734c4ddc0001e3098cf800003dbb2ee40003f00327e0000003ea13bc0002989296180001c62f190400026d75adc000030af18edc0001917b5ff80000d7744fe400017ee07ae0000036d7d6bc0001e8db9f180000c958f60400009c1418c0000343d4dbdc0003764d4af80003710878e40003a7fac1e00002023a49bc00037cd9d018000204957704000332dfb7c00002f597e0dc0001ee3bd9f800011e8161e4000399d4ace000032ae07cbc0003bae6211800035c8018040002a2bdaac00003d3ae65dc000088f4b4f800005da286e40001959f9fe0000357655bbc000148105e1800034378110400037844b5c00000374556dc0000ed0247f80002075ee7e4000137a0a2e0000212129ebc000346b71718000364a63e04000066fa40c00003a782c3dc0000f5c062f80003fa43a0e40000de9949e00002e7f1e1bc0000648be81800019fc0bf0400000b7b5fc000029b6548dc0000fbb8d1f80001ed2759e400020167a4e000006dc434bc00009cf539180001cc95f0040002c8f0e2c00000eddaaddc00004e91ecf8000358fb8ee4000352f007e00000e13fb3bc0001f183f618000070a179040001f3a6cdc000004627eedc0003ca783ff8000191486fe400023479dae00003008ff6bc0003ab91bf180002a8775604000396beb8c00001996a7bdc00039563eaf80003eeaa98e40000483c61e000015670e9bc0003a21b7018000198de57040002640417c00003dd2ac0dc0001c579f9f80000b339c1e4000153508ce00000b449dcbc000344268118000216c3b80400004ab24ac00003516785dc0003992594f800013187e6e4000273adbfe00003612a3bbc00034390fe180003de9af10400032a2b15c000009797b6dc000055e0e7f80001e2b2c7e40002ce2e42e00003e5dd3ebc00020ecd77180000dd715e040000d1a2e0c000008fab23dc0000231ec2f800036c2340e40000dabae9e00002e9c001bc0001db54c8180000c7ed1f040003b8f0ffc00003d23b28dc0000f920f1f80003cc1c39e400037954c4e00000e6f914bc0002385d19180003a733900400030597c2c00001cae5cddc00025d9c0cf800023448aee4000103cea7e00002b97193bc00028dc316180000a3a39904000002092dc0000344220edc0003249fdff80003f33ecfe40001c52afae00001ca3d56bc000032601f18000262af7604000256ed98c0000364cd5bdc0002ef31caf80001da2bf8e40001806741e00003737bc9bc0003d6735018000195a8f7040000267237c00001289b60dc0003bee759f80003bb23e1e40001d2a22ce000021d6dfcbc0003929da1180003ace39804000210ca2ac000020100e5dc00015cea34f8000071b406e4000106391fe0000170a5dbbc00036946de1800038f8f91040000c32635c00001d08ed6dc000058f7c7f800014f6267e40003695c22e00000c6f01ebc00026b90971800031453be0400023179c0c00003e1ef43dc00000496e2f80002f42c20e40002caf4c9e00002444161bc0002f6d368180001b3e83f0400014181dfc00000ac87c8dc0003684e51f80003b29ad9e400035d8224e000007da2b4bc00018743b918000242fd70040003043362c0000327f22ddc0003d8ef6cf8000339f60ee400007b0987e0000251a233bc000163f776180003938bf9040002fcae4dc000032d1d6edc000094a6bff800001d94efe4000354b55ae00001a24b76bc000146443f1800029b91d604000058f538c000039ccffbdc0003ea906af80001a03a18e400000270e1e00001552669bc000237b2f01800028580d70400001d3997c00002170540dc0000fc3479f800020b3941e4000384c30ce0000216985cbc000271ba01180002e06e380400037c73cac0000188a505dc00019e2a14f800006be466e40003c0493fe00000bc01bbbc000280c07e180002f79d71040001659995c00003fe2436dc0003b4c967f800025d0a47e40002fa20c2e000021379bebc0001b402f71800035bbfde040003343360c000033729a3dc0002905d42f800007affc0e40000d2ba69e00000941981bc0001152048180003eaaf9f0400016d017fc000014a0fa8dc0003d5a371f80000ec3eb9e4000043ee44e000035b5e94bc000028fc99180001e5a210040002eee742c00000277e4ddc0002fb078cf8000347c92ee40002925527e00003360013bc0000bfa49618000007f119040003613fadc00000d2138edc000303dd5ff800006a6e4fe4000140d67ae000013409d6bc000019ad9f180001c8faf6040002da4e18c000019e1edbdc000315874af8000124ce78e400036bc4c1e0000367e049bc00000d7fd01800007e5f77040000baa1b7c000017ce5e0dc00020f61d9f800023f0f61e40002296aace00001d80e7cbc000350c82118000075c218040002e767aac00001ba4465dc00010936b4f8000343b086e400038ffd9fe0000014975bbc0002226a5e180003dc8a11040001fe5ab5c000009cd356dc0001fb9c47f80001a840e7e40003bdeaa2e00003462c9ebc0002349917180003da843e040001e06c40c000026d98c3dc00011f6262f80001f3fda0e400021f4b49e0000102bfe1bc00016255e81800023862bf04000369b55fc00001367748dc0001a0ded1f80000194159e400005239a4e00000530e34bc0000e20739180002490bf00400034c96e2c00000f618addc0003ace7ecf80000fad98ee4000000de07e000009fddb3bc00026dddf618000219a379040000c840cdc00003f325eedc00028ede3ff800022a4a6fe40003a567dae00001b4f9f6bc0002221bbf180001485556040000fef8b8c000015bec7bdc00037f69eaf80000142498e400007a5661e00002176ae9bc000194b1701800006d6857040000723217c00001d828c0dc000348eff9f800029343c1e40001d39a8ce00003655fdcbc000027cc8118000028f5b8040000dbfc4ac00001772d85dc0003374394f800020819e6e400017a1fbfe00002f6343bbc0003dcb6fe180001f914f1040001c7f115c0000142cdb6dc0002cbcae7f800022978c7e40001f50442e0000103f33ebc00028d4b77180003ba2b5e040001b6a8e0c00002ce4523dc000014d4c2f80003f92940e4000380dce9e00003788201bc00023356c8180000b4631f0400029bf2ffc00003caed28dc0003aa32f1f80003892a39e40002275ac4e00000cddf14bc0002b39b1918000081ed900400036f51c2c0000399ebcddc0002aefe0cf80003743aaee4000106b8a7e0000178df93bc0003f30916180003a4d1990400023e732dc000008fd80edc0001ed19dff800008354cfe40001bdf4fae00000f36356bc000302ba1f180000f78176040001399f98c000030c1f5bdc0000ac53caf800036961f8e400027c1141e0000073c9c9bc0003aac1501800039a8ef7040001759c37c00001791560dc0002ab8159f800015445e1e40003a0c82ce00003198ffcbc00027dd3a1180001bb6d980400021adc2ac00001f2cee5dc00014c9834f80003fd3a06e4000328031fe00001306bdbbc0001f5f0de1800034c9191040000125835c000027da4d6dc00016e05c7f80001d27c67e40001c14622e00000247e1ebc0001921697180002457dbe040003b493c0c00002360d43dc000114c8e2f80000b99e20e400023496c9e000036c3f61bc000204ed681800037b523f040003c00fdfc00000a689c8dc000183b851f8000143fcd9e40000849c24e0000217b0b4bc0001c4f9b9180003ac6b70040001445162c00002d7b82ddc000374cd6cf80000fd680ee400000d1b87e0000317e833bc000097d1761800030871f9040002328c4dc0000321cf6edc00033ab0bff800033362efe4000385f35ae00003812176bc0001517e3f180001b0abd6040002183f38c00002bec5fbdc000354f66af80003a07418e40003ff0ee1e000028ebc69bc000383e0f01800005a92d7040003131397c00000c58340dc0000bc2279f8000074e341e40003d2250ce00000e4c65cbc000149d801180002698038040000e8a5cac00003716705dc00034ea814f80002189666e4000297cb3fe00000f9afbbbc00009ca27e180003dec371040003ae9395c00001adc636dc0002a1bf67f80000bfbc47e400019856c2e000034de7bebc000250f0f718000361e1de040003b1c560c000010ebfa3dc0002cdeb42f800013781c0e40003e6f069e00003a87f81bc0002434e48180001b9319f040000dbf77fc000003649a8dc0002570171f800006cecb9e40001220444e000021fb094bc0003bcba9918000000001004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 28 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 28 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 28 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 28 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 28 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 28 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (branch (a := 4552) (p := 16384)
                                (branch (a := 4552) (p := 32768)
                                  (tape_leaf tape sound 28 4552 65536 28 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 28 37320 65536 27 (by decide) (by decide +kernel)))
                                (tape_leaf tape sound 28 20936 32768 25 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 28 12744 16384 23 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 28 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 28 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 28 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 28 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 28 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 28 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 28 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 28 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 28 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 28 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 28 6120 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 28 14312 16384 24 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 28 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 28 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 28 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 28 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 28 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 28 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 28 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 28 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 28 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 28 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 28 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤28 ∧ gstep (tr (row n 4198400)) (cut n+d)=false :=
  finish (q := 4198400) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(28+1) = (4198400 : Nat) % 2^(28+1)) :
    ∃ d, d≤28 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x22
