module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x27
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨134221824, 1792, 512, 0xf4020004000319043ddc0002ff3a1ee40002a06f63bc0001debe6904000139683edc00008008ffe400001ec2a6bc0003e0e166040003a1d28bdc0001fe3768e400010fbd39bc000239dce704000312ac10dc0003ae5171e40003f7038cbc0002642d68040002886cb5dc00019b97d6e400013e454bbc000158994104000110d246dc00010179b7e4000293c7cebc0000ab7d0e0400008205b3dc000330b290e400012c4571bc00015a2a4f0400024d0ed8dc00016da6a9e40002407f24bc0003abd7e00400019a40dddc000259793ee40001577943bc0001842409040002b8bcdedc0002609fdfe400020fae06bc000089f9c60400024ab12bdc0000ba8308e40001908919bc00038537c7040003465130dc00008e52d1e40003dedaacbc00025f1448040003388fd5dc0001f704b6e40002f744abbc0003243821040003fa9fa6dc000231db97e400028c24eebc0000b50eee040001ee4e53dc000101ee70e40003a19f11bc0001ad07ef040000955a38dc0000a297c9e40000631904bc0000ac0d000400017fcf3ddc000039311ee40000d58263bc000098fd6904000190893edc0002afe5ffe400003771a6bc0001592a6604000151458bdc0000f8b068e40001a45239bc0001c8cbe70400005d1310dc000062e471e40000259e8cbc000071aa680400015a0db5dc0001dd82d6e40001449c4bbc0003feae4104000055e346dc000321e4b7e4000029bacebc0003fa6e0e04000272aab3dc00027fbd90e400029caa71bc0000c7b54f040002da03d8dc0001a40fa9e400004ef824bc0002a15ce0040000da17dddc000320803ee40002798a43bc000037bd09040002a57bdedc00028c1edfe4000339ed06bc0002f376c6040001bb7a2bdc00019d7408e40000ad0419bc00038138c7040000de7430dc00036dc1d1e40000fde5acbc0000d8f7480400015634d5dc0002a2f7b6e40002ab95abbc00013a8721040002718aa6dc0000f9c097e40001767deebc00014281ee040000fa5b53dc0003a71b70e40002cc5c11bc0001b9f0ef040000a52f38dc0001a952c9e40000e90804bc0000e0fa00040003557c3ddc0001b4021ee40002d1f763bc000237b669040001c4a03edc00029680ffe40003bdeaa6bc00022d7966040001bc3a8bdc000127df68e4000105d539bc00038074e70400020f9410dc0000a1f971e40000b5bb8cbc0000d1956804000154e4b5dc0001b23fd6e400031f8d4bbc00024f3141040003594a46dc00031d11b7e40000de2fcebc000004a50e040000483db3dc000328fa90e40003c27d71bc0002c2124f0400005bf6d8dc0003e5cea9e40001900724bc00006ddfe00400032788dddc00026ec13ee400035af143bc00038efc090400024cd4dedc00018837dfe40002d88606bc000054f1c6040001d1092bdc0002b9cb08e40000422119bc00024cffc7040001584930dc0003fbbad1e400031f72acbc0003ec9c48040003e2b7d5dc0000d8fcb6e40000bd6cabbc0003cde02104000011a7a6dc000375c397e400009e1ceebc00022736ee040002584653dc000183e670e400032ce711bc000123cfef040001695238dc00031e0fc9e400018c7104bc0002754500040001d9173ddc00012bc91ee400020a8a63bc00003ec569040001ba213edc00002a4dffe400020779a6bc0002ff6266040002f35d8bdc0002ca6868e400026d6a39bc00019003e7040003415b10dc0003a2ec71e400003b568cbc00026de268040001ec55b5dc00031bdad6e4000076c44bbc00032a5641040003cd4b46dc00018f4cb7e4000220e2cebc000105f60e0400015c52b3dc0001afa590e4000214e271bc0002af8d4f040003a54bd8dc00015697a9e4000360e024bc0001b084e00400013ccfdddc000141f83ee40001d95243bc000065a5090400000e13dedc0002df96dfe400004d4506bc000092eec60400025c422bdc0001b27c08e400000bbc19bc00036340c704000034cc30dc000272f9d1e40002da4dacbc00031c2f48040000462cd5dc0002241fb6e4000032ddabbc0000c91f21040000bc42a6dc0002245897e400037885eebc00015679ee040001041353dc00025db370e4000014f411bc00004478ef0400001f1738dc00008f3ac9e40001297004bc000121d200040002c7543ddc0002200a1ee40003599f63bc0001bd8e690400019e583edc0000ac18ffe40002b2f2a6bc00026cf166040002d2628bdc0000728768e40003436d39bc0002572ce7040000da5c10dc0001688171e40002ecf38cbc0001375d68040003db1cb5dc000394c7d6e4000141754bbc000065c9410400015ec246dc0003ec89b7e400011ff7cebc0000d88d0e0400020d75b3dc0000fde290e4000136f571bc0001dcba4f04000351fed8dc00009ad6a9e40002b10f24bc00017f67e00400005cd0dddc0003d6293ee4000257a943bc0001ca940904000317ccdedc000314efdfe4000386be06bc00037de9c604000169212bdc0001517308e40001ec9919bc0002f3a7c70400029c2130dc0002d982d1e4000348eaacbc000220844804000351dfd5dc0002a434b6e400024794abbc0000abe821040003574fa6dc0003086b97e400005314eebc0001ffbeee040001663e53dc000256be70e400018f8f11bc0002c437ef0400014d0a38dc00036e47c9e40002950904bc0000e83d000400018b9f3ddc00016c011ee400027f9263bc0003236d690400030bb93edc0003c815ffe40002ec81a6bc0003c8da66040002d0358bdc00011dc068e400013c4239bc0003971be7040000f10310dc000350f471e400010ace8cbc000388fa68040002a75db5dc00003af2d6e4000090ec4bbc00038bfe41040003af1346dc00011ff4b7e400003faacebc0002851e0e0400017d9ab3dc0003124d90e40000461a71bc00030d054f040001acb3d8dc0003c6ffa9e400035c8824bc0000eb8ce00400038047dddc0003e8b03ee40000537a43bc0002b52d09040002bcabdedc00028d4edfe400036f3d06bc00005d46c6040003d64a2bdc000396a408e40000cf7419bc00028088c70400039b0430dc00014031d1e40002d1b5acbc000372e7480400026604d5dc000013e7b6e400038a65abbc0003617721040003ab1aa6dc0000bd3097e400018e4deebc0003e051ee040001812b53dc0001deeb70e40001484c11bc00003a00ef040000491f38dc000288a2c9e400028a1804bc0002cbea00040002106c3ddc000061b21ee4000374c763bc0002770669040000a3103edc0002d590ffe40001949aa6bc00004029660400000fca8bdc000188ef68e40000254539bc00022644e7040000fa6410dc000089a971e40002098b8cbc000366256804000109d4b5dc0002f9afd6e40003e0bd4bbc00034ce1410400023ada46dc00011821b7e400007b5fcebc0003d5d50e040003040db3dc000145ea90e40003d00d71bc000348824f04000282c6d8dc000139bea9e40001f1f724bc000374afe004000147d8dddc00004c113ee4000399a143bc00004b8c090400036ea4dedc0000b387dfe4000012d606bc0000b121c604000397992bdc0003b77b08e400019f3119bc00015c6fc704000260b930dc000126aad1e40001c102acbc0003758c480400034727d5dc00008eccb6e40000057cabbc0003f13021040000c537a6dc00011d3397e40000e26ceebc0000a546ee040003147653dc0003d73670e40003b2f711bc00011c7fef04000251c238dc00002c5fc9e40001f5a104bc0001fab50004000001c73ddc000236f91ee4000386da63bc00015f1569040000f3113edc0000eefdffe400038909a6bc0002b5526604000152ad8bdc000160d868e400026bba39bc00034613e7040001bfcb10dc0001cb7c71e40000c0068cbc0002a7326804000085c5b5dc00008daad6e400030cf44bbc0002c4c6410400017ffb46dc0002499cb7e40002c672cebc00032ec60e0400034222b3dc000348d590e400037e1271bc0002aafd4f040003bc3bd8dc0003c1e7a9e40000a49024bc0003f254e00400036edfdddc0003e3083ee400014da243bc0003053509040001eec3dedc00035006dfe40000089506bc0002a45ec6040001caf22bdc000150ac08e40003688c19bc00002fb0c7040003387c30dc00010f49d1e400026f9dacbc00026b3f48040001691cd5dc0000d7cfb6e4000222adabbc00013eef210400016bd2a6dc0003db6897e400000bb5eebc000362a9ee040001aa6353dc00003a0370e40002906411bc00010c48ef040000f6a738dc00038bcac9e40003626004bc000000020004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 32 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 32 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 32 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 32 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 32 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 32 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 32 4552 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 32 12744 16384 25 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 32 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 32 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 32 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 32 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 32 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 32 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 32 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 32 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 32 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 32 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 32 6120 16384 23 (by decide) (by decide +kernel))
                              (branch (a := 14312) (p := 16384)
                                (branch (a := 14312) (p := 32768)
                                  (tape_leaf tape sound 32 14312 65536 29 (by decide) (by decide +kernel))
                                  (branch (a := 47080) (p := 65536)
                                    (tape_leaf tape sound 32 47080 131072 32 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 32 112616 131072 31 (by decide) (by decide +kernel))))
                                (tape_leaf tape sound 32 30696 32768 26 (by decide) (by decide +kernel)))))
                          (tape_leaf tape sound 32 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 32 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 32 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 32 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 32 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 32 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 32 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 32 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 32 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 32 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 32 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 32 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 32 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤32 ∧ gstep (tr (row n 134221824)) (cut n+d)=false :=
  finish (q := 134221824) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(32+1) = (134221824 : Nat) % 2^(32+1)) :
    ∃ d, d≤32 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x27
