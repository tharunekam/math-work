module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x21
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2228224, 448, 512, 0x331c0088000026be5e5b9800234c4aa9c0003eae1fbf58002312ae8b800033d255b218002ba9c45240003a449de4d800024c832a00003ac053a9980027a9857fc0003dd3bb6d58000c78c7f58000396622e4180009ea975c4000244cf55ed80030aef0e800001c5edafb980011b83bc9c0000c98b75f58000f973feb80001a320d5218000467f53240003b17a304d800047372ca000021234f0998000638315fc0003d949bcd580028d90195800013eace0418003208623c40002b3481fed8002697c00800000d85afdb98003aef9c29c0000fb4083f580039b2430b80003fbc3632180035436ad2400036ef9b64d8002b743daa00000603ea2998002ebc9fffc00029f242ed580025f02475800018ba7c64180023cda5dc400013c34eded800099333680000025c5b7b98003c2ac149c0002acf65df5800106d1c6b800027c86ed218001a23fcb24000079bae84d8003cd33e4a00000ff49289980031ba55dfc00038ae374d5800272f0515800030dbed8418001bcd9ebc40001c5ae77ed8000a6b18880000052d665b9800349612a9c0003cd2d7bf58003057568b8000195c4db218001a1e2c5240000c3515e4d8002c175b2a00002b3aeba998003ac9dd7fc000372bd36d5800038b0ff5800020805ae4180039cadf5c40001d8d5d5ed80014fa88e800002b2c02fb980037c473c9c0001ea91f5f580034bd37eb80002611a552180001f39d3240003f043b04d8001f24eaca00000df0070998002592395fc0000f8f43cd58003a76b99580003752d60418003ab87a3c4000360f09fed800253de8080000076667db98002e73a429c0000465103f58000444db0b80002517de3218002ade62d240002aa86364d80020d285aa00002a4fb229980005be87ffc00033db3aed58002d457c7580003997a46418002b122ddc4000196a36ded800017aeb6800001286c37b98003c3cb949c000362faddf58001579c46b80001541d6d2180039d004b2400006228684d8003f72b64a000006c28a89980032be6ddfc00036523f4d58003b395d1580000f35e5841800302336bc400005eb1f7ed80039ed4088000031ef9e5b980020a38aa9c0000c05dfbf58002ecb6e8b800023e015b2180003788452400007dd5de4d8000604432a0000213313a9980036b2457fc00032877b6d58000dc487f580001226e2e418000701d75c40000fc9355ed8002e93b0e8000024731afb980034177bc9c0003a56f75f58001d9effeb800025464d521800398ab53240000c036304d80012ba32ca000030740f09980020cc715fc000388fdbcd58002f134195800018908e0418000a64223c40003e0941fed800301f00080000222eefdb980019addc29c0001960483f580034fc830b80002f2af63218002deeaad2400008ea5b64d80027f9fdaa00001c47aa29980029665fffc000086c02ed580023c0e475800038cd3c641800310565dc40002d0a8eded80016f2f36800001cd51b7b98001efc0149c0000b9525df5800042edc6b8000254caed218003d90bcb24000036d6e84d800001e7e4a00000e30528998000c3595dfc0000e8d774d58003be04515800028932d84180018845ebc40001a7ea77ed8002865d88800001159a65b9800162652a9c000312917bf58001c10168b800034c68db218001737ec524000232c55e4d8000b561b2a00001139aba998000a339d7fc0000409936d58000af8cff5800037c19ae4180032381f5c40002d459d5ed80022acc8e800002db342fb98000e7a33c9c0000737df5f5800353777eb800008e965521800395f5d3240001608fb04d8001d4baaca000020c247099800158bf95fc0001a1983cd58003bc3f99580003b621604180022563a3c40000ad849fed8001792a80800000df5a7db980017476429c00004d5d03f58003ffe9b0b800029331e3218001b4ba2d240000081a364d80027c6c5aa000019fef22998003fe7c7ffc000177ffaed580015283c7580001cc2e46418003d2e6ddc40000f8576ded8003e0aab6800002363837b980008777949c00028706ddf58000522846b80000ac416d218002cf844b240000adb4684d8003c48764a00002795ca8998002c00addfc000078aff4d580013f39d15800003cd258418000f2576bc40001e955f7ed8000e1e808800002ceade5b98001796caa9c0001ca49fbf58003adb2e8b8000091dd5b218000d33445240003fa31de4d8002bd6032a000026b5d3a9980021fc057fc0000b253b6d580032f447f5800034c5a2e418003c99175c400014c1755ed800356970e800001c825afb98001247bbc9c00001b0375f5800368abfeb800039578d5218001c4075324000338a2304d80029f7f2ca00002b14cf0998001c93b15fc0000c391bcd580036f4819580001f114e0418001f73e23c4000315801fed8000d004008000027ba2fdb98000b741c29c0002363883f580005afc30b80000e67b63218001d8bead2400028ac1b64d8003190bdaa00001d2f6a2998002a9f1fffc0002e61c2ed58002912a4758000119dfc64180035b125dc40001335ceded80025a2b368000023e0db7b980032e84149c0003dbde5df580037aa9c6b80001932eed2180030437cb2400038bc2e84d8003b02be4a0000310f128998000adfd5dfc0002df2b74d5800217385158000304b6d84180022ac1ebc40003f1c677ed8003ceb988800000251e65b9800246892a9c00013d057bf5800081ad68b80003c30cdb218001c47ac52400025b895e4d80034b7db2a00000b7b6ba9980011a25d7fc000180c536d580010f38ff580001946dae418001f8e5f5c40000148dd5ed80003f808e80000217e82fb98000bc2f3c9c0003d499f5f5800210eb7eb800030522552180020d41d32400022bbbb04d80002846aca00003c31870998000bdab95fc0000768c3cd580007cf3995800019e5560418001298fa3c40001d5089fed8000d1e680800002efae7db980020992429c0002114903f58003e2a5b0b800010975e3218000dffe2d240001245e364d800117205aa00002c2a322998001d6107ffc0002b08baed58001135fc7580003fcf2464180036a5addc40002012b6ded8003ce56b6800002d42437b980011903949c00011452ddf58002d43446b80001b0656d218001d1f84b240002bcd0684d80026a5364a00002e120a899800177feddfc0000884bf4d58001100dd158000106e658418002ec3b6bc40001fd39f7ed8000147c0880000294f1e5b9800384b0aa9c0001c4b5fbf58003854ee8b8000239d95b218002c6c0452400010fadde4d8001270c32a000003ae93a9980019c9c57fc000293dfb6d5800267a07f580001f9762e418000000575c40002e3ab55ed8002e8a30e8000008cd9afb98000f28fbc9c0002df6775f580006257feb8000394fcd5218001d7b353240003bc4e304d8000be2b2ca000024798f099800348df15fc00013265bcd58001c1ac19580003f2b0e04180019a5a23c4000046bc1fed80019c480080000143b6fdb980017d65c29c0000681c83f58002ae9030b800021997632180005662ad240003fc9db64d80032857daa0000154b2a29980026d5dfffc0001a2b82ed58002a0a647580000f4cbc6418001d67e5dc400022720eded8000c7f7368000011c39b7b98003d0c8149c000176fa5df580003275c6b80003ebc2ed2180009463cb2400017c6ee84d8001b09fe4a0000314bd289980034f615dfc0002761f74d58001eb2c51580003a9bad841800055fdebc40001b2a277ed80034b7588800001dc1265b980008bcd2a9c0002dd797bf580021b1968b800031b20db2180024e46c52400015a3d5e4d800307a9b2a000002b02ba9980011961d7fc0003bc2136d58002d004ff580003e0f1ae4180023329f5c4000375a1d5ed8001a4c48e800002d19c2fb980025a6b3c9c00039d55f5f580024fcf7eb80000256e5521800108add32400029797b04d8002b8d2aca00000d25c7099800216d795fc0002f3203cd580006d8799580002a1f9604180007eeba3c400033cbc9fed8001d8728080000340927db98000867e429c0003a9e503f58001e781b0b800038cd9e3218000f9822d240000d1a2364d80035de45aa000034cf72299800209e47ffc0002ab87aed580015bebc758000306a64641800114feddc40000d19f6ded8001a7b2b6800002c2f037b9800369ff949c0001a46eddf5800273c046b80000d4396d2180034fdc4b240001402c684d8002af1f64a00002a1b4a8998000b932ddfc0002b007f4d5800007a1d1580000a26a5841800206ff6bc40001e6fdf7ed800000000880000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 31 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 31 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 31 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 31 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (branch (a := 584) (p := 2048)
                          (branch (a := 584) (p := 4096)
                            (branch (a := 584) (p := 8192)
                              (branch (a := 584) (p := 16384)
                                (tape_leaf tape sound 31 584 32768 29 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 31 16968 32768 31 (by decide) (by decide +kernel)))
                              (branch (a := 8776) (p := 16384)
                                (tape_leaf tape sound 31 8776 32768 30 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 31 25160 32768 29 (by decide) (by decide +kernel))))
                            (tape_leaf tape sound 31 4680 8192 25 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 31 2632 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 31 1608 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 31 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 31 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 31 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 31 104 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 31 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 31 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 31 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 31 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 31 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 31 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 31 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 31 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 31 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 31 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 31 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 31 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 31 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 31 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 31 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤31 ∧ gstep (tr (row n 2228224)) (cut n+d)=false :=
  finish (q := 2228224) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(31+1) = (2228224 : Nat) % 2^(31+1)) :
    ∃ d, d≤31 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x21
