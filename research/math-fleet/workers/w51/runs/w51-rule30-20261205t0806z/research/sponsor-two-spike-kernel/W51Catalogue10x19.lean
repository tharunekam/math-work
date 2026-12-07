module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x19
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨525312, 3584, 512, 0x2f8000201000200bb39410001c904f3010002f590f2410000133ede01000230955d4100037d7e97010000d403064100034fc32201000209bb59410003946b93010002fe0fd24100013833be010001f0497d410000d42cb701000286af664100000ae602010001eaad394100023eeaf30100038b6af2410002e624de0100000e375d4100022b2c97010001d259064100037109220100033a4559410003eed993010002462dd2410003b081be010000e5b37d410003aa36b7010000a18566410002b9b8020100022b73394100018a6cf3010002a198f2410000bd96de01000001dd5d41000383d697010003f4ab06410000901b2201000301d3594100026513930100017a77d24100015ebbbe01000041117d41000010d4b7010001aa8766410002ad4e02010001d715394100023772f3010000b212f2410002e88cde0100034aaf5d410002fe4497010001c0a106410000565122010001acfd59410002b1b19301000172f5d2410003bd69be010002bc6b7d410000175eb7010001b1fd66410002833002010002dccb39410002dcd4f30100019d20f2410001edcede01000305055d4100032f4e970100038033064100027bf3220100001c0b59410003997b930100007cbfd241000143a3be01000121b97d410000e5fcb7010002cf3f664100034c760201000278bd39410003de1af301000386baf2410000b114de0100018a275d410001543c970100016b490641000341f922010002a3b559410001108993010002245dd2410000aa31be01000043637d4100020086b7010001755566410000bf0802010003e9c339410002267cf30100037868f24100039ca6de010003178d5d4100020b66970100002a1b0641000131ab22010001792359410002768393010000e347d2410003fd2bbe01000105a17d410003b2c4b7010003e99766410003575e02010000994539410001f242f30100008542f2410003893cde010000bdff5d410000aa94970100002bf1064100011fa122010003ae0d594100016a6193010000eb45d241000125d9be0100032b3b7d410000c22eb7010000aead6641000007c002010001d0fb394100031bc4f30100017350f24100011b7ede01000245d55d4100004bbe97010000d343064100032503220100037dfb5941000135ab930100026ccfd241000150f3be010002c7897d410001a2ecb70100010d6f6641000061a6020100011e6d394100018c2af3010002b7aaf24100023264de01000129775d410000ee6c970100030d9906410003ddc9220100015b85594100004a1993010003216dd2410000d441be010003a8f37d4100026e76b7010002c04566410002b6f8020100002e33394100033dacf30100013358f241000191d6de010002a11d5d410000599697010001c36b0641000112db2201000094935941000139d3930100015537d241000167fbbe0100021f517d410000ee94b701000101c766410003d88e0201000331d539410000e6b2f3010001ad52f24100036eccde01000030ef5d41000007849701000358e1064100004b1122010002b6bd5941000202719301000273b5d2410001fd29be010002d22b7d410001b09eb7010002fe3d66410003cf7002010002130b39410001ed94f301000007e0f24100022b8ede010001e5455d4100006b8e970100015a7306410002b133220100026ccb5941000366bb9301000333ffd24100027de3be010003dff97d410002ffbcb7010000e47f66410002653602010002917d39410003be5af3010002e2faf2410001c654de01000353e75d410003c97c97010001d4890641000133b922010003d3f559410000284993010000039dd24100009d71be010003f8237d410001bfc6b7010003039566410001294802010003dc833941000260bcf30100035228f24100034866de010003f3cd5d410002e8a697010000e85b06410003eeeb22010001bb635941000280c3930100011807d2410000506bbe0100017fe17d410003ff84b7010001c5d766410002b21e02010001150539410003f882f30100022d02f2410002dffcde01000253bf5d410001c6d49701000243310641000360e122010000524d594100003721930100017105d2410000a099be01000058fb7d410002606eb7010002e6ed6641000317000201000109bb394100002404f3010003e890f2410002783ede0100017b955d410002287e970100020b0306410002f4c32201000384bb59410003896b93010002590fd24100019933be01000189497d410001b92cb7010003dbaf664100000de60201000053ad3941000369eaf30100004c6af24100011d24de010003b1375d410002ba2c970100019b5906410000e209220100003b4559410002cbd993010002cd2dd24100030b81be01000214b37d410002a136b70100027285664100011eb802010002b27339410002916cf3010003aa98f24100015296de010001a0dd5d41000230d697010002f7ab06410001431b220100018ed3594100021413930100023177d24100033bbbbe01000082117d410000d9d4b70100001f8766410003784e02010003c415394100031272f30100030512f24100038f8cde010002b7af5d4100034f4497010003e3a1064100005d5122010000a1fd594100006eb1930100011ff5d24100023869be010001ff6b7d410003c85eb701000118fd664100017e3002010000ffcb39410001d5d4f30100028c20f24100025ecede0100032e055d410000c44e970100004b3306410002dcf322010000e90b59410002507b9301000307bfd24100018ca3be010001a6b97d410003defcb7010001423f66410003cd76020100002bbd39410002951af3010001f3baf2410001ac14de010001f3275d4100038b3c97010000f249064100026cf92201000056b559410002bf8993010002395dd2410002c931be010001c6637d410001c386b7010002c65566410000e00802010001eec339410002857cf30100000168f241000381a6de010001748d5d410003026697010000311b0641000348ab22010001f62359410003ab8393010003b047d2410000362bbe010002c4a17d4100028dc4b70100023c9766410003405e02010002d445394100032342f30100019242f24100004a3cde0100008eff5d410000c5949701000084f10641000194a122010000cd0d594100018f61930100006045d2410003a8d9be010002b63b7d410001672eb70100015fad6641000012c00201000275fb3941000040c4f30100021650f2410001a07ede01000172d55d41000028be970100028243064100002a03220100021efb594100007eab93010002bbcfd241000029f3be010001ee897d41000013ecb7010000066f66410003bca602010000cb6d39410003b72af301000348aaf2410002c764de010001ec775d410000076c970100011c9906410003b6c9220100026a85594100037919930100009e6dd24100020341be0100004ff37d410000e776b7010003454566410001f1f8020100000f3339410002e6acf30100033c58f2410001c0d6de010003781d5d410002f89697010002766b064100005bdb22010001df9359410000fad3930100036c37d2410002e4fbbe010000fe517d4100006d94b7010003d2c7664100005f8e02010003a4d539410001f9b2f30100020c52f24100035fccde01000129ef5d4100024a8497010000d7e106410000481122010001d5bd59410000e77193010000bab5d2410003c429be010001f12b7d4100026d9eb7010001a93d66410003de7002010003b60b39410003f494f301000138e0f24100022e8ede010001b6455d4100004a8e97010003c97306410001ee33220100024dcb5941000257bb93010002fcffd241000258e3be01000138f97d410003aebcb7010001db7f66410003f23602010001707d394100030f5af30100030bfaf24100011754de010002c8e75d410000607c970100029389064100019ab922010003e2f559410000674993010001bc9dd24100013e71be0100018d237d41000294c6b7010001ac95664100029248020100001f8339410000f7bcf30100002328f2410000d766de0100034acd5d41000215a697010000155b064100020feb22010003a06359410001c3c393010001f707d2410000516bbe010000e2e17d4100031a84b701000330d766410003e91e020100024e05394100011f82f30100029602f2410000aafcde01000292bf5d4100005dd497010001bc310641000119e1220100015d4d59410001382193010000ae05d24100015799be01000301fb7d410000cf6eb701000339ed6641000000000201000⟩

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
                    (tape_leaf tape sound 35 72 512 14 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (branch (a := 328) (p := 1024)
                        (tape_leaf tape sound 35 328 2048 18 (by decide) (by decide +kernel))
                        (branch (a := 1352) (p := 2048)
                          (branch (a := 1352) (p := 4096)
                            (branch (a := 1352) (p := 8192)
                              (branch (a := 1352) (p := 16384)
                                (branch (a := 1352) (p := 32768)
                                  (branch (a := 1352) (p := 65536)
                                    (tape_leaf tape sound 35 1352 131072 33 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 35 66888 131072 33 (by decide) (by decide +kernel)))
                                  (tape_leaf tape sound 35 34120 65536 30 (by decide) (by decide +kernel)))
                                (tape_leaf tape sound 35 17736 32768 29 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 35 9544 16384 27 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 35 5448 8192 23 (by decide) (by decide +kernel)))
                          (branch (a := 3400) (p := 4096)
                            (tape_leaf tape sound 35 3400 8192 23 (by decide) (by decide +kernel))
                            (branch (a := 7496) (p := 8192)
                              (branch (a := 7496) (p := 16384)
                                (branch (a := 7496) (p := 32768)
                                  (tape_leaf tape sound 35 7496 65536 30 (by decide) (by decide +kernel))
                                  (branch (a := 40264) (p := 65536)
                                    (tape_leaf tape sound 35 40264 131072 33 (by decide) (by decide +kernel))
                                    (branch (a := 105800) (p := 131072)
                                      (tape_leaf tape sound 35 105800 262144 34 (by decide) (by decide +kernel))
                                      (tape_leaf tape sound 35 236872 262144 35 (by decide) (by decide +kernel)))))
                                (tape_leaf tape sound 35 23880 32768 29 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 35 15688 16384 27 (by decide) (by decide +kernel))))))
                      (branch (a := 840) (p := 1024)
                        (tape_leaf tape sound 35 840 2048 19 (by decide) (by decide +kernel))
                        (branch (a := 1864) (p := 2048)
                          (branch (a := 1864) (p := 4096)
                            (branch (a := 1864) (p := 8192)
                              (branch (a := 1864) (p := 16384)
                                (branch (a := 1864) (p := 32768)
                                  (tape_leaf tape sound 35 1864 65536 31 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 35 34632 65536 31 (by decide) (by decide +kernel)))
                                (tape_leaf tape sound 35 18248 32768 29 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 35 10056 16384 27 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 35 5960 8192 23 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 35 3912 4096 20 (by decide) (by decide +kernel))))))
                  (tape_leaf tape sound 35 200 256 13 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 35 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (branch (a := 104) (p := 1024)
                        (tape_leaf tape sound 35 104 2048 19 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 35 1128 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 35 616 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 35 360 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 35 232 256 13 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤35 ∧ gstep (tr (row n 525312)) (cut n+d)=false :=
  finish (q := 525312) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(35+1) = (525312 : Nat) % 2^(35+1)) :
    ∃ d, d≤35 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x19
