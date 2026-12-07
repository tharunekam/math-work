module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x18
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨266240, 224, 512, 0xe46801040001f213ca1db003518d172d80024f4d5dda3001419465c000016cce1701b002dfd64679800137092e2e3002b90e86dc0001c2d14285b0020e718e358001323b99b23003e5d517f80002565afb79b002eb8da061800308d59da630021653f7e40000a19fd4bdb0037a29a98d8002f9a6a37a30004d5e72e000007ffcb421b0000a15dd59800127d74a0e3001dc880ebc0003363d6465b003ca47c5158001bfbd71123002c724e718000172d4cf59b000ff565f018000c8a18ac63001a1f3ce040003b6eccd1db001a703ce2d800142a616da3001df9990c00001c3b79001b0000fc5b579800331c42d2e30033b6f73dc0003a5127585b0022dc52335800160023eb230036eda52f8000094d76479b00215c5736180037aaa28a630012c5550e40002a09927bdb0020a7f748d8003c14d4a7a3001186639e000020f0e8921b000809dd6598002c621710e300347c7b1bc000219de0f65b002a375fa1580025c1f64123000c07d5818000197bc2259b0031b3f240180023486c5c63001bf540f040002e9fa0c1db0015a5ec92d8002ee2987da30007f576fc0000274acd101b001182b847980036670542e3002620598dc0002bd0e9485b00166c1103580016162c3b230024be4e1f80000d127b179b002ce34f661800007c85fa630029a29e9e400036cb35ebdb00294a79f8d800290dbd17a300227da14e00002ea609e21b0025ffa33598001620d440e3002efcc64bc0000a761e265b00328a687158001f2b73712300240de0918000202365559b003567711018001fa8618c630028036a004000395f64b1db0014a02402d8002c1a96cda3002bb4132c000034125e601b00190654779800158eef72e300381ab1ddc0002c4aa6b85b003d808dd358000474fe4b230016c2c1cf8000025b97e79b000f3f785618002ce4deaa630036e3a7ee40001fb05e5bdb003daa8428d8003a134807a3000347d97e000036e74eb21b003c213585980001dcb6f0e300293d403bc0003d2aab965b00317d908158001058a3a123002b4764618000113b9b859b000dd602a01800373d81fc63001c5fbc9040002db91f21db000c8779f2d8002aad545da3003a9bbfdc0000239c8ff01b002bee8ce7980018a99e62e3000366f1edc0001131f9a85b0030f18563580000500a1b230004f4dcff80002bd040379b003bc674861800205ef35a63001227b9fe400028d8eccbdb0028cd4218d800221104b7a30023adbaae00000ecbcac21b0006ef2d559800007cde20e3001c66746bc0002c132bc65b00225f44d1580034fa8b91230037e47af18000375487759b001ff703701800013b702c6300366f786040001cd07751db00295cec62d8000fb426eda3003374f08c000017115e801b003e1186d798002d480352e300302446bdc000188e26d85b0015f4fab358000e479d6b2300179ca7af80002af908c79b002c9caab618003b65e20a63003bcf648e4000018752fbdb00137e6fc8d80023844427a30036bd8b1e0000228188121b003aa1bde598000b3af590e3001dfe059bc000393b97765b0010e9272158001c5478c123003b05ce0180003b070ea59b00103fffc018002fe1cfdc6300289e8070400008f7ff41db0008aa2012d80024cb5efda3002ad3e07c000031dfc7901b00257246c7980036434bc2e3001f7f4f0dc0000db13fc85b0038a89b835800114fbabb2300020fda9f800020a178979b00104645e6180012ebc27a63000212b11e40001c269b6bdb001782a278d8003a61b597a30026fe71ce0000285ab3621b002f9342b59800113e86c0e300220126cbc00005c323a65b00334ae1f1580036ec50f1230011cbb111800026d9d3d59b003b9ce29018002687640c6300367c788040003f5fcf31db0004a0d282d8002fc0ba4da3002a00dbac000011c8e3e01b0017700bf798000e88bef2e3000f97195dc00037022a385b003ec7165358003dc5a3cb230033fb844f80002c1a93679b001b05dbd618001641772a630007ac076e40000cd5e1dbdb002361f7a8d8001cf36c87a3000def7cfe00000ea64f321b000461520598002e15dc70e3002c648ebbc000092a7a165b002c32ff0158002c8c54212300339e42e1800020b90e059b000124b2201800373a297c63003afa261040001dfa26a1db0002047372d8002065f7dda3003401a45c0000207ceb701b001a7d8267980004d3b0e2e30007de766dc000369776285b00093bf2e3580000aa7f9b23002be6337f80001d2899b79b00226cf00618000c44fbda630024e04d7e40002695574bdb002bc78898d8000833c837a3002ff6612e00003a63a9421b00342d67d59800135b6aa0e3002f1d02ebc000363fd4465b0036753e51580028a3d911230034fde07180002be816f59b002a5083f018000feffaac630036d232e040000e7b7ed1db001c374ae2d80026e8e76da30002669b0c00002e40bb001b001879215798003e9264d2e3001cecf93dc0003b9a65585b003065c03358002f95e1eb23003f12c72f80002db99c479b000a5c953618003f28e08a63000dcadb0e4000370f047bdb002a426d48d8002f257aa7a3003698099e00001819ee921b000d0cf765980010ce2110e3000bc19d1bc00030d38af65b0035e591a1580006a77c4123002676ff818000039370259b00132d144018000da7765c63002ba65af0400024d8aac1db00351e0a92d8002f54be7da3003575d4fc000025fc9b101b002631b2479800040bcf42e3003d95778dc0003dd7eb485b000610e703580011d4f63b23000d102c1f800033d589179b0021c4716618002b803bfa63002271b89e40000986f7ebdb002f37a7f8d80001d57317a3000d4a2f4e000005db1fe21b003d6f3935980027c2be40e30033b3244bc000041668265b002089867158002e0da97123002e5c929180002db85f559b00255c83101800365b278c63002aa0e40040002c1d06b1db0022572a02d800265298cda3002204292c000027ed0c601b000d0c5a77980032179172e30032488fddc00031f2c8b85b002decfbd358001c11284b230012c8b7cf80001bc711e79b0027640656180037cbccaa63002e68b5ee40003658485bdb002000fe28d8001b298607a30028b4037e00003d57bcb21b0033abc7859800105ee8f0e3000648123bc000294ae9965b0031f16a8158003f99e9a1230026362261800001821d859b000fcf78a018002f7a93fc63003f322a9040001dc26d21db00139017f2d80037a5425da3002fa739dc0000043959f01b0021da36e798000ef9a462e3001ac37fedc0003971bfa85b0024dc0363580038b9881b23001679daff80000e6476379b00111caa86180014c16d5a63000344dbfe4000236e42cbdb000f1c2418d800263222b7a3001ac1f8ae000010f1a4c21b002e78d75598000c493420e3001d6f6e6bc00006b881c65b002d2372d1580006967d91230033f718f18000279411759b001cff6d7018000175da2c630028874260400033a51d51db002fb0b662d800179ed4eda3001ff3228c00003bd244801b001d8314d7980000449552e300232e8cbdc0002b0da0d85b002d8ad4b358000172e76b230020525daf800039270ec79b00024c3cb618000ad6fc0a63003975828e400035d318fbdb0033883dc8d8001968be27a3002386f11e0000394cfa121b000d483be5980026ea1f90e300042d979bc0000aada9765b0030e495215800190b06c123000dc9ac01800036d1b0a59b002535a5c01800380921dc6300088bc270400005611d41db001aeffa12d8003fda64fda3000f08ea7c0000385a89901b003dfe94c798000c18a9c2e3000afc5d0dc0003a0b81c85b003762898358001bfce8bb230001ebe09f800023bc3a979b001de523e618003b37107a63003a1aeb1e400010e1756bdb002025f078d8001fe79397a300148b73ce0000002a39621b0016d554b59800255e70c0e300277434cbc00035d0c9a65b0000a07ff158003dc972f123002953b3118000362069d59b0029bca09018002e3daa0c630037bc2a80400030722d31db002979c082d8000126c84da30019831dac000007b3c5e01b0007c6f9f798003c4f28f2e30031909f5dc000299e38385b000735b453580012df59cb23000a209e4f8000279429679b003e9abdd6180001ca512a630030c3116e40000ddc5bdbdb000d7f4da8d80015a32287a3003f9cbefe00003ed5b9321b003afab0059800059bbe70e30038dd00bbc0000b0170165b0026f1450158001d6d8a2123000766d8e1800019f158059b00300f0420180002d6277c6300000000104000⟩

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
                        (tape_leaf tape sound 27 456 2048 18 (by decide) (by decide +kernel))
                        (branch (a := 1480) (p := 2048)
                          (branch (a := 1480) (p := 4096)
                            (branch (a := 1480) (p := 8192)
                              (tape_leaf tape sound 27 1480 16384 27 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 27 9672 16384 23 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 27 5576 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 27 3528 4096 19 (by decide) (by decide +kernel))))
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
                          (tape_leaf tape sound 27 1000 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 3048) (p := 4096)
                            (branch (a := 3048) (p := 8192)
                              (tape_leaf tape sound 27 3048 16384 27 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 27 11240 16384 23 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 27 7144 8192 21 (by decide) (by decide +kernel))))
                        (branch (a := 2024) (p := 2048)
                          (tape_leaf tape sound 27 2024 4096 20 (by decide) (by decide +kernel))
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
    ∃ d, d≤27 ∧ gstep (tr (row n 266240)) (cut n+d)=false :=
  finish (q := 266240) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(27+1) = (266240 : Nat) % 2^(27+1)) :
    ∃ d, d≤27 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x18
