module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x33
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8590065664, 896, 512, 0x1c8000800002738dc29c00001b3830b80000d11aad2400034c0fdaa00002b975fffc00021e9e475800010bc65dc4000294ff36800002d3b0149c00018d1dc6b800000d9bcb24000221b7e4a00003aec95dfc00005f145158000180f5ebc4000269ed8880000281552a9c00013d3168b800000baec52400021311b2a000011e09d7fc0001c69cff5800003cb1f5c4000284dc8e800000cef33c9c00031d877eb800018025d32400034e4aaca0000011af95fc0000dd4f99580002ed33a3c400023fda8080000154e6429c00004419b0b800022e8a2d2400015d9c5aa000015eac7ffc00018973c7580002d696ddc40002065ab6800000fe07949c0003a0b846b8000335144b2400002a1764a00001a4baddfc00021de9d15800027b876bc4000222d808800000c89caa9c0000b4c2e8b800000c6445240002cbf032a000018db057fc000200347f5800035fe175c400033de70e800001554bbc9c0001ea3bfeb8000094375324000103ef2ca00003e56b15fc0002ba3819580003face23c40001531400800002c8b1c29c0000a16c30b800017eeead24000107dbdaa0000391e1fffc0000b17a47580002eca25dc40003dcdb368000033ef4149c00035b79c6b800008087cb240001233be4a000012ecd5dfc00009f08515800039a31ebc40003a2498880000344392a9c00000f9d68b80000e4eac524000182edb2a000021015d7fc0000b248ff5800036c95f5c400038a508e800000533f3c9c000057bb7eb800009c91d3240001adf6aca00002d27b95fc00030e83995800035f3fa3c4000137f6808000037e02429c00030fb5b0b80001b78e2d2400030eb05aa00003ea407ffc0003212fc7580001f96addc40002f986b68000019c13949c000064a446b80000b1c84b240002af0364a00001912eddfc0003917dd15800022e2b6bc400020c2c088000010340aa9c000087bee8b80001635045240002947c32a0000035cc57fc00005c907f5800000ff575c40003fa730e8000035e7fbc9c0002be47feb800039b2353240000cd5b2ca00002068f15fc0000a07c19580000ecca23c400036ef8008000013ef5c29c0003eca030b800006552ad2400018cc7daa00003744dfffc0002763647580000abee5dc4000138a7368000038bf8149c0001c705c6b80003f2f3cb2400019bcfe4a000003f315dfc0000c57c515800013f0debc400006d058880000232bd2a9c0001f4e968b80003e156c52400026b99b2a00003db51d7fc0000e814ff58000123d9f5c40001b2948e8000038f3b3c9c000325ff7eb80001b77dd3240002fc22aca0000265c795fc0000687799580003ecbba3c400035a42808000032bee429c0003f6b1b0b8000117b22d24000324945aa0000029347ffc00020bdbc7580000ca8eddc40000ec82b6800003158f949c0002e65046b80000c9cc4b240002f84f64a00000a742ddfc0001c171d158000372ef6bc400001ef0088000001734aa9c0001a9dae8b80002158c45240001285832a00000382857fc0001fd3c7f5800014ad975c4000248df0e8000015f73bc9c000286a3feb80000bb8f53240003e5272ca0000350d315fc0000d76019580002a23623c40001082c008000010289c29c0003edf430b80000e566ad240000b093daa000000f59fffc0003051247580003a46a5dc40000784336800001f85c149c00017b01c6b80001cc4fcb24000359a3e4a00000d4d55dfc0001198051580000aa69ebc40002a7818880000318d12a9c0000744568b80001b4b2c5240003f425b2a00003a86dd7fc0002a2c0ff580002bc9df5c40001ca788e800000e0173c9c0001e8c37eb800019ae9d32400010bfeaca000013fb395fc000046db995800013f37a3c40001260e808000003b6a429c0003825db0b8000093562d240002c3385aa000036cf87ffc0001efa7c7580002d9d2ddc40001bbfeb68000023e5b949c0000cb8c46b800022f304b2400011dfb64a000004bb6ddfc00024125d15800026ce36bc40001a78408800003db08aa9c0001a2c6e8b80000e61845240000517432a00000c97457fc000341b87f58000329ed75c40000a46b0e8000036f87bc9c0001387ffeb8000122fb5324000083132ca00001891715fc0001b2a419580001531223c4000089400080000266cdc29c000096f830b80002c95aad240002a04fdaa00000d735fffc00037e5e47580002da865dc40001bf3f3680000384f0149c00009b5dc6b80001035bcb2400017af7e4a0000293895dfc0000595451580001b335ebc4000144ad88800002a3152a9c000184f168b8000192eec52400015cd1b2a00003c0c9d7fc0003d65cff5800015df1f5c40001d19c8e8000011b333c9c0000bac77eb80003c565d3240003470aaca00002506f95fc0000f78f99580003e3f3a3c40002641a808000021da6429c00023559b0b80000dbca2d240001aa5c5aa00000416c7ffc00011ab3c75800038856ddc40000b69ab68000021247949c0003b97846b8000253544b24000277d764a0000312faddfc0002bf29d15800015a476bc400029c1808800000195caa9c00000402e8b80000c724452400019d3032a0000235f057fc0001a5747f58000192a175c4000073270e800000680bbc9c0001e2fbfeb80001dbf75324000022af2ca00002f4ab15fc0000de7819580000e98e23c400012bd400800002fdf1c29c000082ac30b80003c1aead240002949bdaa00002a421fffc0003dcba475800028b625dc400032f1b36800003cab4149c00037639c6b80002a647cb240001037be4a00002768d5dfc0001ca4851580001e0f1ebc40002088988800000ea792a9c0001c35d68b800033caac5240001452db2a0000179d5d7fc0003cd88ff5800015355f5c4000098108e800002fc7f3c9c000116fb7eb800008951d3240000c4b6aca00003f4bb95fc000167439958000165ffa3c40001f83680800000f8c2429c0002dd75b0b80001b24e2d240003a1705aa00003fd007ffc0001a06fc75800025e2addc400023f46b680000279d3949c0003806446b80002b9884b240000e8c364a0000001eeddfc00023c3dd1580000896b6bc4000030ec08800001b680aa9c000170fee8b800038d1045240001eebc32a00002cc8c57fc00035cd07f58000251b575c400018c330e800000c3bfbc9c00003707feb8000173e353240000b01b2ca000007e4f15fc0000d83c19580001a70a23c40002cdb8008000025c35c29c0001016030b800039f12ad2400002187daa000011b0dfffc00007476475800035f2e5dc400023ae736800002b3b8149c0003e645c6b800029f33cb240002808fe4a000009a715dfc0003753c515800001e4debc40003ce45888000020b7d2a9c0003ec2968b80003ad16c524000394d9b2a000034511d7fc00005654ff5800000c19f5c400016c548e8000026afb3c9c0000a73f7eb800008a3dd324000259e2aca00003688795fc00013ab799580001ccfba3c40000a0828080000337ae429c000352f1b0b8000382722d24000000d45aa0000081747ffc0003a71bc75800036b4eddc400010fc2b6800000564f949c0003719046b800035c0c4b240001960f64a000032102ddfc0000dcb1d158000343af6bc400033730088000036574aa9c0001601ae8b8000258cc45240000361832a00000896857fc0003a5fc7f580003cd9975c40003b69f0e800000f2b3bc9c0001dde3feb80000e64f532400027ee72ca00002671315fc0000972019580003597623c40000a8ec00800003fe49c29c0002ae3430b8000241a6ad240001f653daa00003b699fffc0003185247580002262a5dc400037283368000004c1c149c00039bc1c6b800030b0fcb2400013c63e4a0000361155dfc00006f4051580000b1a9ebc4000361c18880000089112a9c0000ef8568b80000d672c5240001bce5b2a000012cadd7fc0002b980ff580000f5ddf5c4000171388e8000032f573c9c0000ff037eb800005ea9d32400023bbeaca000023df395fc0002c71b9958000010f7a3c40003aece80800001a6aa429c00000f1db0b800029b962d24000196785aa0000231387ffc00038d67c75800030492ddc40003da3eb68000013f9b949c00014d4c46b8000027704b240003fabb64a000016d76ddfc0000dd65d1580000c4236bc40001594408800001b2c8aa9c00039a06e8b800020d5845240002323432a00001afb457fc000240787f580000e02d75c4000203ab0e8000021647bc9c000269bffeb80000aabb53240002b3532ca00000625715fc0003a8e41958000132d223c4000000800080000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 35 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 35 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 35 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 35 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (branch (a := 584) (p := 2048)
                          (tape_leaf tape sound 35 584 4096 21 (by decide) (by decide +kernel))
                          (branch (a := 2632) (p := 4096)
                            (branch (a := 2632) (p := 8192)
                              (branch (a := 2632) (p := 16384)
                                (tape_leaf tape sound 35 2632 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 19016) (p := 32768)
                                  (tape_leaf tape sound 35 19016 65536 35 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 35 51784 65536 33 (by decide) (by decide +kernel))))
                              (branch (a := 10824) (p := 16384)
                                (tape_leaf tape sound 35 10824 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 27208) (p := 32768)
                                  (tape_leaf tape sound 35 27208 65536 33 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 35 59976 65536 32 (by decide) (by decide +kernel)))))
                            (tape_leaf tape sound 35 6728 8192 25 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 35 1608 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 35 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 35 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 35 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 35 104 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 35 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 35 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 35 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 35 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 35 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 35 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 35 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 35 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 35 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 35 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 35 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 35 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 35 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 35 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 35 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤35 ∧ gstep (tr (row n 8590065664)) (cut n+d)=false :=
  finish (q := 8590065664) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(35+1) = (8590065664 : Nat) % 2^(35+1)) :
    ∃ d, d≤35 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x33
