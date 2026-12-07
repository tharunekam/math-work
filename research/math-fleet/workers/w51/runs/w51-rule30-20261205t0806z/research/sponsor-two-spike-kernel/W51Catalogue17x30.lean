module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x30
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1073872896, 896, 512, 0x2101000800000533dc29c0003726830b80000f24aad240000897fdaa000037345fffc0002302e475800016cf65dc400020d0f368000039e20149c00009ccdc6b8000213ebcb2400026187e4a0000230b95dfc000156e4515800028d25ebc40001f63d88800000ee052a9c00024f2168b80001525ec5240002b741b2a00000f599d7fc0003612cff580002c7e1f5c40002286c8e800000c9033c9c000071977eb800026055d32400020a5aaca00000dc1f95fc00030b5f99580000f603a3c40000108a80800002b7d6429c00013ac9b0b80000769a2d240003154c5aa000019e5c7ffc00002823c75800024146ddc4000218cab6800001a097949c0000c18846b8000254644b2400034ca764a000010a6addfc0000b319d1580001a7f76bc400030cc8088000028cccaa9c0001f5d2e8b80002c2d445240003d2c032a00001b46057fc00028e647f58000310f175c4000077370e800000c55bbc9c0000cc8bfeb800032e6753240002a25f2ca00000745b15fc0002aaa8195800033e9e23c40000fde400800002fee1c29c0000795c30b80002e7dead240003cb6bdaa000033c91fffc0000634a4758000207325dc40003c88b368000001a24149c00014a09c6b800039617cb240001e84be4a000017a9d5dfc0001325851580000e061ebc4000131d988800003b1292a9c0000544d68b800025ddac5240000b41db2a000018185d7fc0000d058ff5800034545f5c4000196208e800003f2cf3c9c00000b0b7eb800028d61d324000252a6aca00001414b95fc0002191399580001e2efa3c400015e4680800000b772429c0001b585b0b80003edde2d24000055c05aa0000231b07ffc00032a3fc7580003debaddc400019676b6800002b223949c0003901446b8000240d84b240000f0b364a00002595eddfc000271edd1580002485b6bc40002631c08800000e150aa9c0003f96ee8b8000370204524000246ec32a0000107fc57fc00026c407f580002f8e575c40000ae830e8000019b2fbc9c00017ab7feb8000129d3532400036f0b2ca0000070ff15fc0000fc4c19580001203a23c4000260e8008000000c05c29c000014f030b800022002ad2400002ab7daa0000156bdfffc00021cc647580001875e5dc40002bb97368000031ee8149c0000ebd5c6b800023003cb2400002abfe4a00003aec15dfc0001394c51580001289debc400033a55888000024cad2a9c0002307968b80002af66c5240002b249b2a000032801d7fc000395e4ff580000ca09f5c40001eda48e8000009fcb3c9c0001bd2f7eb80001be4dd32400034b72aca000029bb795fc0001772799580001720ba3c40001d11280800003f69e429c0000ff21b0b80001bbe22d240002e7845aa0000050c47ffc00003e4bc7580000b75eddc400009352b6800000479f949c0003482046b800022a3c4b240003df3f64a000028dd2ddfc0001cac1d1580003fa5f6bc40003e4a0088000022ee4aa9c0000150ae8b800019a3c45240002ba2832a00002df7857fc00002f6c7f580002530975c40001088f0e8000009b63bc9c00013b93feb8000256df53240003c0972ca000035d2315fc0003f6f019580001316623c4000387dc008000027f59c29c0002d9c430b800031396ad240000ec23daa00001a369fffc000274224758000064fa5dc400030e5336800003e8cc149c0002d5f1c6b80002909fcb2400026a13e4a0000049055dfc00002c9051580002d2f9ebc4000164118880000048412a9c000174d568b80003fdc2c5240001ab55b2a000037afdd7fc00039b90ff580000d64df5c4000019488e800001a8a73c9c000375337eb80001ead9d324000267eeaca00000b40395fc0000444b99580001efe7a3c40003003e80800001c81a429c00004a6db0b80000c5062d2400013d885aa0000248487ffc0002dab7c75800006842ddc40000930eb680000020eb949c000168fc46b80001a5a04b240001e94b64a0000070c6ddfc00022b35d158000205536bc400017ab4088000021c98aa9c0003ae96e8b80001ce6845240002c82432a00003d04457fc0001b6a87f58000137fd75c40001be9b0e8000008157bc9c00021e8ffeb80001a54b5324000045c32ca000000de715fc0003359419580003772223c40000995000800000a07dc29c00011a2830b800004f0aad2400024c3fdaa000007305fffc0000bf6e4758000031365dc40003274f3680000295e0149c0002f70dc6b80002b02bcb240001a147e4a0000326795dfc0000d42451580002fe65ebc4000115fd888000033ec52a9c00021fe168b80001869ec52400015881b2a00000a5d9d7fc0000f76cff5800027ba1f5c4000004ac8e800003a7c33c9c000173577eb80000b195d3240003609aaca00001a05f95fc0003f39f9958000095c3a3c4000211ca808000022216429c00015889b0b80002beda2d2400019f0c5aa00003459c7ffc0003bde3c75800002d86ddc40003330ab68000013e57949c00019d4846b80001b2a44b240003b56764a0000372aaddfc00035559d1580002d5376bc400013b88088000017d8caa9c00014512e8b80001899445240002fd8032a00003a9a057fc0000c9247f58000370b175c40003cef70e800000029bbc9c0000b44bfeb80003fe27532400004f9f2ca000030e9b15fc00019a68195800012d5e23c4000055a40080000167a1c29c0000ff1c30b80003b41ead2400013c2bdaa00002b5d1fffc0000dc0a47580000d4725dc40002fe4b368000016964149c0001bfc9c6b8000000d7cb240002850be4a00002ce5d5dfc0001ed9851580003e321ebc400000c99888000021be92a9c00004a0d68b80000be9ac5240003e85db2a000030dc5d7fc00033798ff5800001285f5c40003e6e08e800001bc0f3c9c00025bcb7eb80003dc21d324000339e6aca00001ae0b95fc00015d5399580001c1afa3c400031c86808000039732429c000070c5b0b80003b91e2d240000c9805aa0000084f07ffc0001417fc75800004b7addc40000b936b680000354e3949c0000b25446b800037f184b240000677364a000002e1eddfc0000692dd1580003269b6bc40001da5c088000037410aa9c00036c2ee8b80000166045240002c8ac32a00003b7bc57fc00026e007f580002af2575c4000234c30e800000e76fbc9c00009377feb800031a1353240002dbcb2ca0000102bf15fc0003698c195800023e7a23c400009e2800800003cbc5c29c0003e4b030b800011f42ad24000087f7daa000026dfdfffc0003340647580003421e5dc400017757368000008428149c00009c15c6b800038ec3cb2400029e7fe4a00003c1015dfc00011b8c51580001aa5debc40001fa95888000032bed2a9c00020cb968b80001b8a6c52400028709b2a000025cc1d7fc00029624ff58000015c9f5c400003be48e800000e20b3c9c00004b6f7eb80003888dd32400038c32aca00003647795fc0001e1e799580001ab4ba3c40002205280800002595e429c0001b161b0b8000080222d24000174445aa00001bf847ffc00037b8bc7580002459eddc400008412b6800003e8df949c0001afe046b80003ed7c4b2400019d7f64a00001ea12ddfc00002081d1580001d61f6bc4000203e0088000022e24aa9c000359cae8b80003647c452400033ae832a0000267b857fc00028aac7f5800002e4975c4000209cf0e800002db23bc9c000222d3feb80003e79f53240000b3d72ca0000085e315fc0000173019580002b3a623c40000f09c008000036f99c29c0000f68430b80001f9d6ad240000b3e3daa000026629fffc0001cce247580003cf3a5dc40002b29336800001bf8c149c00026cb1c6b800034bdfcb2400002ed3e4a0000184455dfc0003dfd051580002b5b9ebc4000277d1888000006d012a9c0002859568b800017102c5240002fd15b2a00003a0bdd7fc000193d0ff580001320df5c4000172888e80000147673c9c000172737eb800014e19d324000109aeaca0000246c395fc0001db0b9958000303a7a3c40002b2fe80800002fe5a429c00019eadb0b800037ec62d24000395485aa0000345887ffc0002ca77c7580001d882ddc40001a04eb68000010f2b949c00014dbc46b800016c604b240001280b64a000015786ddfc00034ef5d15800007d136bc40002e9f40880000270d8aa9c00002156e8b8000226284524000283e432a00001378457fc000240687f58000100bd75c40002845b0e800000b617bc9c0002f3cffeb800011b0b5324000279032ca00003842715fc0000175419580001256223c4000000100080000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 34 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 34 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 34 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 34 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (branch (a := 584) (p := 2048)
                          (tape_leaf tape sound 34 584 4096 21 (by decide) (by decide +kernel))
                          (branch (a := 2632) (p := 4096)
                            (branch (a := 2632) (p := 8192)
                              (branch (a := 2632) (p := 16384)
                                (tape_leaf tape sound 34 2632 32768 29 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 34 19016 32768 30 (by decide) (by decide +kernel)))
                              (branch (a := 10824) (p := 16384)
                                (tape_leaf tape sound 34 10824 32768 29 (by decide) (by decide +kernel))
                                (branch (a := 27208) (p := 32768)
                                  (tape_leaf tape sound 34 27208 65536 34 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 34 59976 65536 33 (by decide) (by decide +kernel)))))
                            (tape_leaf tape sound 34 6728 8192 25 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 34 1608 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 34 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 34 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 34 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 34 104 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 34 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 34 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 34 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 34 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 34 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 34 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 34 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 34 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 34 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 34 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 34 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 34 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 34 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 34 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 34 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤34 ∧ gstep (tr (row n 1073872896)) (cut n+d)=false :=
  finish (q := 1073872896) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(34+1) = (1073872896 : Nat) % 2^(34+1)) :
    ∃ d, d≤34 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x30
