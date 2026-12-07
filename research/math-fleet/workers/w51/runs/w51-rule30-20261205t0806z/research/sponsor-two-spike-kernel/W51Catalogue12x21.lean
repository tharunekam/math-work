module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x21
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2101248, 224, 512, 0x3d0220804000269cb731db0039a9ea82d8001d27724da30033f753ac000025e5cbe01b00026de3f798000c63c6f2e3001be8815dc00030f162385b003cfcae535800148d4bcb230028f02c4f80000916db679b002132d3d6180034825f2a63002e109f6e40003261b9dbdb0030bddfa8d8002406c487a300329a04fe0000155a47321b003b458a0598000f697470e3002f19c6bbc000305402165b002e15770158003dcc2c21230010dccae180001fd1b6059b0011d32a201800032bb17c63001dd5fe10400022ef8ea1db000994db72d8002a3fffdda3001f484c5c000039b693701b002fefea679800118128e2e3001489ce6dc00002e76e285b0012fecae358001837579b230025ec4b7f80003bcac1b79b002015680618003b0cc3da63001b0eb57e4000350d4f4bdb001c46b098d8001e4ec037a3003e57192e0000317891421b002ea47fd598003ca2b2a0e3002f204aebc0001d329c465b00129ad65158003c72d111230017422871800022f35ef59b0012ae6bf01800319552ac630004770ae0400014bd56d1db00037982e2d8000882ff6da3001f75e30c0000129fe3001b00133cb95798000595fcd2e3000879813dc0001951cd585b000686883358000d0bd9eb2300125e9f2f8000151cd4479b00033f6d3618000d91b88a63001a37e30e40000d338c7bdb00280e5548d800359b92a7a30003c4719e0000146e86921b0018292f65980023a64910e3002290a51bc000008df2f65b00053b29a1580039db5441230028b9c78180003783c8259b0033387c40180000035e5c6300172a92f04000333dc2c1db002fdcb292d80004c9b67da300111adcfc00000c9aa3101b00099e7a4798000b87e742e300243b6f8dc000163553485b000e79ef0358000cb3be3b23003777741f80000ffe51179b001ea409661800029f73fa630033d6409e4000007fcfebdb0006c94ff8d8002d544b17a3003e90874e0000041987e21b002c11d1359800129e1640e3000207cc4bc0003931a0265b00231dbe7158000b39617123001be74a918000036637559b0016556b10180017673f8c63003a425c004000309efeb1db001645b202d80007b370cda3000c81c12c00000ba2b4601b0015dfc27798000f1e8972e300266f07ddc00016c230b85b002b8113d358002203604b230031f3afcf80002deac9e79b0022eb3e56180004b8c4aa630021618dee400013d7b05bdb0001f9c628d8001e25de07a3001ed06b7e00002ede14b21b002bcbcf8598000e6e20f0e30017146a3bc0000f6271965b00021a02815800122ec1a12300082fba6180000da215859b0017d120a018001f3debfc6300246fa29040001a5e0521db000f8a2ff2d8002fd16a5da300307b51dc00002e7c91f01b001cb5eee798001e329c62e3003976d7edc0000437f7a85b0031165b6358001974f01b2300382f72ff8000151b3e379b00399dd2861800343c155a63002d5913fe40000389cacbdb0028db8c18d80014568ab7a3000b6470ae000015c1ecc21b00129daf55980020f9dc20e3001532f66bc00018abc9c65b003e5b1ad15800008c559123002edfe0f18000274879759b0039b54570180025d3b22c63002490da60400016487551db000b636e62d80006353ceda300207f1a8c0000187f4c801b001a92acd798000b6c8d52e3000d0754bdc0003e8038d85b0023f35cb3580028540f6b23001288b5af80001f66c6c79b003f5124b61800267c240a63001cd8da8e40003b1e10fbdb000306b5c8d80017083627a300297ea91e0000082b42121b000af813e59800283c2790e3001f631f9bc00021e821765b0014619d215800337b2ec123000ff4f40180003bdae8a59b0031986dc0180001a119dc63002d583a7040000b235541db0002651212d80022e5ccfda300311b127c00000e9b51901b001ea98cc798003f8c51c2e3002c14b50dc0003ba1b9c85b001841118358000b6bb0bb23003096389f80000e6d22979b002b558be61800393a487a6300266ba31e40002212cd6bdb0023c10878d800111a6b97a30021ff8bce0000231e41621b002fe77cb59800077018c0e3000bcaeccbc0003c5871a65b003fc7d7f1580015c9eaf123002e3cab118000391e51d59b002379e89018001c7df20c63003d01d280400006706531db0023f57882d8002ae9f04da3003c3315ac00002020bde01b00376c91f7980000d620f2e30007c4e75dc00001f1b0385b000a771c5358003c07b1cb23002c40864f8000024921679b001265f5d618000101c92a63000079196e4000261f73dbdb002391f5a8d8001548fa87a3002eb1e6fe000025cc41321b0028c9d80598001263b670e30039d878bbc0003980f8165b00060a7d015800076bc22123002abf10e180002213f0059b002e775c2018000e8def7c63000f62381040003b7514a1db0016abc972d800349caddda30012c9ce5c00002b5869701b00383c8c67980015f1aae2e3003105d06dc00007dcac285b0034c350e358000d88419b23000c94297f80003ffc17b79b000095e2061800049821da630013dfa77e40002f8c654bdb0012ada298d80004d9d237a30025e63f2e000009c1a3421b00241a65d5980012f0aca0e300306188ebc0003aea7e465b003b3fa4515800221fcf1123002d80867180002dbf04f59b003efa9df0180004a390ac6300081294e040001445b4d1db0028cce4e2d80039c0b96da3000dc9e10c000032b4c1001b000b90435798002965fad2e3000c021f3dc00003ba7f585b0022f50a335800364e8beb23003a170d2f80000a548e479b000bb7bf36180024bcaa8a630030e45d0e400031bd4a7bdb0024b63f48d8000d43aca7a3001a88cb9e0000018cb0921b0012bab5659800256ccf10e30039c5d31bc000196898f65b000ee457a15800113e5e41230030de6d8180002ea99a259b002d8b6a4018001ee8945c63003f1848f04000223e58c1db0031940492d8001ef0907da30032348efc000007a5b5101b0028ab2047980037621d42e3003a7e618dc000003ec1485b0001c23903580009d6643b23001d42861f80003ce5d3179b0027998766180025899dfa63003e9c369e40002f1e8debdb00299051f8d8002a545517a300002b994e00003b0691e21b0018fbfb35980023259c40e3003be7fe4bc000199476265b0002d490715800391d8b71230030832891800010ed1d559b001c99f91018000f22398c630013a8020040000614ccb1db0037d0fc02d8000d635ecda3003a860b2c0000043d16601b0018e95c7798000554d772e3001a6e29ddc000110bdeb85b003f71f5d358003db5e64b2300267a29cf80002696bfe79b0023fdd056180038a076aa6300073b9fee40001e5a665bdb0022a9ac28d8002846e007a3000cb7117e00000b35d6b21b003ab9fd8598001723fef0e30023db183bc00031ccb3965b00158228815800001c2ba1230023176c618000076cd3859b0004d38aa018000558a9fc63000aedd490400007c71721db002e2f91f2d80023ddac5da3001afb57dc00002dd357f01b00391044e79800280b2662e3003343e9edc0002077a1a85b0023996d6358002a66621b2300174194ff800013fa98379b000896ac86180010166b5a6300059f71fe400007e164cbdb0010ba0a18d8002cbf7cb7a3000a2392ae0000094492c21b001555d555980038c94620e30023ec0c6bc000371c53c65b002a3a3cd1580001a7d39123003ec182f1800001ed1f759b001426eb7018003c2e482c63002b8cf060400027fc7f51db0001d9e462d80002812eeda30015c7c88c000010f2f6801b0010147ed798001a669b52e3002e76debdc0003e840ed85b000eec32b358003a4a956b23003af9dfaf8000188b70c79b00378be2b618003334ea0a63000f0b6c8e400011428afbdb002478b7c8d80006596c27a3002b77c31e000025ff10121b0039bee5e5980015387d90e3001bb2fd9bc0002f0e5f765b0021eebf215800009540c123001536660180001ff096a59b0005c6f7c018001e1dc7dc630033dce87040003ea11741db00347e1812d80012f766fda3001ce1787c000016e9ff901b00236c0ec798001e9eb3c2e3000ff0f70dc000301cc7c85b002bf653835800270902bb230017ae329f800039d4d0979b00035f0de61800215a9a7a630017ac591e40002514736bdb0032685a78d8003fa7ed97a300125979ce000022105b621b0032d72ab5980012711ec0e30029559ecbc0002ef5fba65b000d2269f158003b0718f1230010b7f911800001ec3bd59b003ac9fa90180023f52c0c6300000000804000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 25 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 25 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 25 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 25 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 25 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (branch (a := 456) (p := 8192)
                              (tape_leaf tape sound 25 456 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 25 8648 16384 25 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 25 4552 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 25 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 25 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 25 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 25 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 25 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 25 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 25 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 25 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 25 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (branch (a := 2024) (p := 8192)
                              (tape_leaf tape sound 25 2024 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 25 10216 16384 25 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 25 6120 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 25 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 25 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 25 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 25 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 25 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 25 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 25 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 25 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 25 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 25 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 25 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 25 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 25 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤25 ∧ gstep (tr (row n 2101248)) (cut n+d)=false :=
  finish (q := 2101248) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(25+1) = (2101248 : Nat) % 2^(25+1)) :
    ∃ d, d≤25 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x21
