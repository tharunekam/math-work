module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4096, 448, 512, 0x1cff800040003df55e02d8000628252c00000d0a7e7798000cd623ddc0000386b7d3580026383bcf80000f867256180016ea81ee400006b9da28d80001d0af7e000002b06b8598002bc1d63bc0001f5bc681580035dfce61800005bb24a0180016fa069040002cb65bf2d800041ad5dc000003a7f2e798003050e3edc0003d930763580037bf6eff800007706686180036de2ffe40000b769018d8002c5fd4ae0000317c2b559800308aca6bc0001b081ed158001557dcf180001a5b217018000e32766040000d319262d80020fae68c00003e2148d798003df688bdc000148628b358003292e1af80000d05c0b618003e46968e40001b66d9c8d80010f11d1e000031216fe598003a34f39bc000309a192158002c006001800019a9b9c0180014c7ee7040002409f612d80003b30e7c00003c5c60c7980032e7210dc0003bbb3d83580010dfc49f80002bd25fe618002a24771e400020718478d8000f7e7fce00002ff260b598001bb058cbc00025f49bf1580001539f1180000259749018000acb36804000209e9c82d8003d6979ac000032ed8df79800161b6b5dc000012fd85358002201ca4f8000291619d6180037de1d6e400023cc29a8d800192192fe00001319a40598002e9174bbc000097251015800231214e180000f66f82018000462741040000f0bbd72d80020d0825c00000bff586798003934446dc00007d2fce358001f64ad7f800013b85e0618002944bb7e40001358b698d800158d6b2e0000047d61d5980022c01cebc00010cae0515800353182718000284d41f018000ef370e040002acf78e2d8001238750c000032f4d75798000ae8bb3dc0003980c63358001184a12f80000be5fb3618000b98090e4000175b5348d80024d8879e000013212165980000a4771bc0002d8303a158001854798180001e03de4018001c8844f040000de75892d8001170fafc000005344447980019228d8dc0001230f503580033ee1a1f8000080f5b6618002086ca9e4000116ffdf8d80035e6c54e000012b67735980034b4d24bc0001b97dc7158002ae0cc9180000c10951018003fed5e00400026f24002d8002e094f2c00000cf0f0779800068aedddc0001e1791d3580029301dcf800013b51c561800140773ee400025320028d80031cab57e000036af498598001f65743bc00032adac815800266b4861800020e32ea018001edc20904000089bb5f2d80032bf53dc00002d56a8e798003ec32dedc000396841635800305b58ff80000cae1886180031b51dfe4000007af618d80005bee6ae00002594f15598000f95406bc000107188d158002a641ef1800011de2f701800105dbc6040001fa13862d80017ac248c00000f65fad798000a5eb2bdc00026e146b35800108a0baf80000795a6b61800313b108e400019835bc8d8000973771e0000324379e598002841f19bc000340eeb2158000edcc201800005c453c018001b9d5c7040000037cc12d8000005e47c000023fda2c798001464f30dc00026ff8f83580033b33e9f8000366639e618001f86cd1e40002d7fb678d80038527dce000031e516b5980038a28acbc0001cb055f158002b3a2d1180002e52e69018003618e48040003de5be82d80034f8afac0000243e0ff7980016195d5dc00014451a5358001ff6004f800020b7dfd618002d02eb6e40001a5153a8d8002af6e0fe00003a29960598002fa4aabbc0001da94b01580024642ee18000157b7e2018001f1b2210400000e42f72d800235c105c00003cb9ee67980027051a6dc00008ad86e358003abf0f7f80000df5a40618001618197e400008cd8498d8002314bd2e000001910bd598003ee16eebc0001951325158000ad3ac71800029dd77f018003c194ee040002c370ee2d8002e17d70c000008519d579800197ac53dc0002fea143358002ddd932f8000256e393618002968870e4000080ed948d80024c70d9e0000155bcb6598000696511bc0002563dda15800040fa38180002a54b840180026c85ef040003b3b0e92d8001d5308fc00002a0dae4798001159438dc00014b1a30358003f2ae81f80002929d56618002009dc9e40002f2a13f8d8003b9d5b4e00001967cd359800118af04bc0001b37e27158003d582e91800031fa171018002dd9700040001ab00e02d8003416d52c000019f46e779800172e13ddc000089427d35800018dabcf8000220d02561800393631ee400030360a28d80024451f7e00002f347b8598001d03063bc000003b96815800012e1e6180000bcc14a018003b6636904000037aabf2d80014dc85dc00000d6c82e798000dccf3edc00019e8376358001a3d7eff800001a0d686180027cffffe400017988018d8003da4e4ae00002d2f9b5598001489fa6bc0003e44ced1580032166cf1800003ddf17018002e3fc660400037d64262d800248f168c0000052ef8d79800208678bdc0001b6e38b3580031dfb1af800009c250b618003fea668e400029cae9c8d8002fe54d1e00001979bfe5980021e1839bc00010c22921580025ebf00180000d0589c018002cc39e70400003866612d8000da4de7c00001dd1b0c7980032add10dc0001ee14d8358001a25f49f80001a292fe618001986271e40000cf2b478d8000f3a4fce00000318b0b59800153608cbc0003533abf158000f618f1180000515049018000f284680400018696c82d8002a7ae9ac00003318fdf79800110f7b5dc0002514a853580010e37a4f800015e149d618001eddcd6e40002a6359a8d8000ae602fe000012c8940598000fb4e4bbc0003305c101580010e9c4e18000262b682018000b388410400036150d72d80029c9f25c00000c2da867980031bad46dc00009f18ce358003ed87d7f800022f2ae0618002061eb7e400023f50698d8003094bb2e00002a02d1d59800225d4cebc0002817105158000f9c327180003733f1f018002ab7c0e040003f3f68e2d80024a8250c000016fdc75798002f97cb3dc00012ad56335800207af12f80000fbdcb3618000462790e40002b580348d8002f5ad79e00001dd4116598001b65071bc00003a6b3a158001b3f898180002ffa0e40180024c534f04000026f6892d80014d08afc00000531f44798000c05dd8dc00013cc6503580030d94a1f80002a52ab6618003e5d5a9e4000188b8df8d8001632154e000001fae73598001990a24bc000193c2c7158001b2a5c91800020ca0510180021f36e0040000fd47002d800063b5f2c0000123280779800311b9dddc00016a6e1d358000bb0edcf80003f7cec561800378be3ee40001f4f7028d800259f057e00000e71b985980026e6c43bc00000c5fc81580009c15861800002ac9ea01800313b3090400025bdc5f2d8002c0d43dc00003b83f8e798001232ddedc00002ee51635800164468ff800023e2c8861800037a8dfe4000204c6618d8003513d6ae000027b501559800260ef06bc00028b4b8d158002e724ef1800015493f70180002a74c6040000ca20862d8002ddc548c00001b642ad798002a5582bdc000292196b358003abfdbaf8000102436b6180014fa608e400002c34bc8d80029ea671e0000213249e59800367ca19bc00007267b2158002fbdf2018000274a03c018001b902c7040001f5cfc12d8000002b47c000013c9f2c79800180aa30dc0002b273f8358001257ee9f8000092ba9e618003aa7fd1e40001e9f2678d80022460dce00003ad386b5980029a17acbc0000b3a65f1580004061d1180000b96b69018000bc5d480400032884e82d800284bffac00002ccd7ff798003ae26d5dc00022bcaa5358000e20704f80001e5eafd6180022e6db6e40001350e3a8d8002d4af0fe000020d5460598003c08babbc00010537b0158000625fee1800006caee2018002cd05210400033dd1f72d800065e805c000011449e6798001250ca6dc0003f5bf6e3580004061f7f80002828340618002f5a297e400006007498d8003a1e4d2e00000f1f5bd598001e9a7eebc0003c060251580019617c7180002ef247f0180027833ee040002e615ee2d8002682e70c000009e86d5798003175953dc0003b57c43358002a2c032f80000fa1093618002117570e4000366a2948d8000e73fd9e0000239f3b6598001cd2e11bc0001e830da1580010c7d381800006bf084018000ac72ef0400025131e92d8000da798fc000018b25e4798000048138dc000005a1303580029cbd81f800004b0856618000f3a0c9e40003da6c3f8d80000af8b4e0000061f9d35980016a9604bc000060fb271580029c2de91800013a107101800000000004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 27 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 27 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 27 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 27 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 27 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 27 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 27 4552 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 27 12744 16384 25 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 27 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 27 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 27 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 27 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 27 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 27 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 27 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 27 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 27 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 27 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 27 6120 16384 23 (by decide) (by decide +kernel))
                              (branch (a := 14312) (p := 16384)
                                (tape_leaf tape sound 27 14312 32768 27 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 27 30696 32768 26 (by decide) (by decide +kernel)))))
                          (tape_leaf tape sound 27 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 27 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 27 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 27 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 27 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 27 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 27 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 27 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 27 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 27 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 27 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 27 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 27 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤27 ∧ gstep (tr (row n 4096)) (cut n+d)=false :=
  finish (q := 4096) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(27+1) = (4096 : Nat) % 2^(27+1)) :
    ∃ d, d≤27 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12
