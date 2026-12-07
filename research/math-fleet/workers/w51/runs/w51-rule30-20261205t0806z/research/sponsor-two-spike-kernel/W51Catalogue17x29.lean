module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x29
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨537001984, 448, 512, 0x32d48008000025ab6fdb980008865c29c0003711c83f58002459030b80002029763218000ab62ad240002619db64d80012d57daa0000377b2a29980024c5dfffc0002c3b82ed580021da64758000393cbc6418001cd7e5dc40001bc20eded800134f7368000030b39b7b98002f9c8149c0003f7fa5df580001b75c6b80000bec2ed2180009f63cb2400001f6ee84d8001d39fe4a00000f3bd28998001f0615dfc0001331f74d580033c2c5158000288bad841800224fdebc400000da277ed8000c675888000026f1265b9800378cd2a9c0000b4797bf58001901968b800013020db2180038f46c5240001f53d5e4d8000d8a9b2a00001b402ba998003b461d7fc0003f72136d58002e504ff580003c1f1ae4180010829f5c400004ca1d5ed80007bc48e800002529c2fb98002096b3c9c00021455f5f5800370cf7eb800026c6e55218000d3add3240003f497b04d800119d2aca00002dd5c709980014bd795fc00026c203cd58001908799580003b8f960418003d7eba3c4000077bc9fed80036172808000029f927db980038b7e429c00033ae503f58001d081b0b80002cdd9e3218000f8822d24000342a2364d800152e45aa0000103f72299800290e47ffc00028487aed58001beebc7580000f1a64641800057feddc40001bc9f6ded800036b2b6800000cdf037b98003d8ff949c0003cb6eddf58001b0c046b80002b9396d21800000dc4b240002552c684d8002921f64a0000298b4a8998002f632ddfc00033307f4d58001eea1d1580003b96a584180030dff6bc40001d7fdf7ed80025d0008800003cfa5e5b98001ef84aa9c0003fd21fbf580031b6ae8b80001ade55b218000f25c45240000d689de4d8002a48832a00003e7453a9980039dd857fc0003a47bb6d58003ebcc7f5800020ba22e4180017a6975c40003a08f55ed8001a02f0e800000d92dafb980017043bc9c0001814b75f58002e1b3feb800038d60d521800399bf53240003dd3a304d8002a9f72ca00001f5f4f09980032fc315fc00014b89bcd5800092d0195800021dece04180007ac623c4000385081fed800093bc00800003991afdb980036ab9c29c0001ed0083f580034fe430b80003388363218001f0f6ad24000191b9b64d80002503daa00002d8fea2998003c509fffc000202e42ed58003954247580001c067c6418002879a5dc40001d974eded8000117336800002d505b7b98002ae6c149c000129365df58001aa11c6b80001ddc6ed2180027fffcb240000397ae84d80007373e4a00001488928998002ab655dfc000104a374d58001ee3051580001fe7ed84180036d19ebc40003ed6e77ed8000aef1888000005f9665b9800366a12a9c000055ed7bf5800133b568b800023204db2180017fa2c524000121915e4d80015ab5b2a00001a7eeba998000c65dd7fc00002b7d36d580011c70ff580000b445ae418000966df5c400024195d5ed8001e9e88e800003a5802fb9800297073c9c00002d51f5f58001cc137eb80000285a55218002e579d3240002b703b04d8000138eaca000039a4070998003b96395fc000085343cd5800035ab99580000936d604180024747a3c400013cb09fed8001c09e80800002fa267db9800242fa429c0001a41103f580032a0db0b80002d73de3218002b5a62d2400033ac6364d80008b685aa00003f7bb2299800173a87ffc0003c773aed580019917c7580001b6ba46418001c162ddc40002fde36ded8000786eb6800002faac37b98001d08b949c000365baddf58000c45c46b80003fe5d6d21800273404b240002a1e8684d8001cbeb64a00003abe8a89980027926ddfc0002ce63f4d58002e8d5d1580001621e58418000f5f36bc40001c771f7ed8000771408800000e439e5b980018bf8aa9c0003f01dfbf580005ef6e8b800005ac15b218001794845240000d415de4d80008a0432a0000146713a998003306457fc000051b7b6d58003fc087f580000072e2e41800018dd75c4000145d355ed8002e37b0e80000176f1afb980035fb7bc9c00014baf75f580023c2ffeb8000186a4d5218002ee6b532400002476304d800243e32ca000006b00f0998000ff8715fc000059bdbcd58003ed74195800037148e0418002cb8223c40002ab541fed80037f300080000377aefdb98001ea1dc29c000074c483f580031e0830b800028fef63218003db2aad2400025f65b64d8000235fdaa00001ba3aa2998000afa5fffc000120802ed5800011ce47580001b493c641800099165dc400012668eded800099ef36800001a291b7b98003f080149c000208925df580022fadc6b800011d0aed218002384bcb2400037216e84d800237a7e4a00003d3452899800067195dfc0001b31774d58000f3445158000080f2d8418003d685ebc4000264aa77ed8002bd1d88800003985a65b98003dc252a9c0000ced17bf58000324168b800038ba8db218001a13ec524000262055e4d80008921b2a0000172daba998001caf9d7fc0001a85936d58001494cff5800007459ae4180017a41f5c400028599d5ed8003d18c8e800001d1f42fb9800246e33c9c0003ddbdf5f580027a377eb800023dd65521800373b5d32400002ecfb04d800260faaca000010864709980002f7f95fc0002f4583cd58003627f9958000171e1604180013223a3c40003a4c49fed8002a3ea80800001eb1a7db98000d136429c0002b29d03f58003d229b0b8000139f1e32180008d7a2d24000001da364d8002b5ac5aa00002392f229980028e3c7ffc000308bfaed58002e6c3c7580003b56e464180037ea6ddc4000050976ded8001ddeab6800003ca7837b98001ab37949c000361c6ddf58001e56846b8000036816d2180029cc44b24000189f4684d8001b9c764a00001d71ca8998002744addfc0000efeff4d58000d3f9d1580000f71258418003d3176bc400003b15f7ed8001262808800000ed6de5b980013aacaa9c00006109fbf5800343f2e8b80000fb9d5b21800308f44524000386f1de4d8001e0a032a00001cc1d3a9980007a8057fc0002b613b6d58001d8847f580001961a2e418003be5175c4000274d755ed800289d70e800003c065afb980032f3bbc9c00028cc375f58002f0ebfeb800018c38d52180009fc753240001bfe2304d8001c13f2ca000029d0cf0998000de7b15fc0000ee51bcd580030308195800030254e0418002687e23c400019dc01fed8003eec40080000084e2fdb980030781c29c00013b7883f58000aa3c30b80002493b6321800192fead2400039081b64d800115cbdaa000004136a29980025d31fffc0002b25c2ed5800095ea47580001029fc641800108d25dc40003269ceded80024f6b36800000b3cdb7b98002d744149c00032a9e5df580020de9c6b80000c36eed2180036d77cb240003ef02e84d800005ebe4a000024a3128998002ecbd5dfc0001186b74d58003107851580001b6f6d8418003f301ebc40003640677ed80006e79888000001ede65b980018ec92a9c000151457bf58002006d68b80002654cdb21800154bac5240003afc95e4d80009ebdb2a000034c76ba99800280e5d7fc0001a60536d580001878ff580001dfadae418000eea5f5c400025b4dd5ed8000c7c08e800003efa82fb98003996f3c9c0003fed9f5f5800368ab7eb80003076255218001d681d3240001e67bb04d80028f86aca0000252d870998002d06b95fc0003b7cc3cd580004533995800035f9560418001fb4fa3c4000055489fed80001da680800001216e7db98002e452429c00011e8903f58003bc65b0b800035ab5e32180022fbe2d240002979e364d8000cfe05aa000002ce3229980032bd07ffc0003f1cbaed58001309fc75800013b3246418000bf1addc4000343eb6ded8001cf96b6800001e46437b980011f43949c0000b792ddf5800126f446b800011da56d218002c2b84b240000fe90684d8001461364a0000328e0a8998002533eddfc00004e0bf4d58000a54dd1580001482658418002087b6bc4000355f9f7ed800183bc08800000a731e5b980033d70aa9c00038075fbf58003858ee8b8000015195b218003500045240001d16dde4d800318cc32a000000ba93a998002795c57fc00010d9fb6d580025b607f580001dbb62e4180019f4575c40003126b55ed800241630e8000033a19afb98001d94fbc9c000197a775f580028f17feb80000acbcd521800221f3532400005c0e304d80026d6b2ca000002858f09980017f1f15fc00004ea5bcd5800281ec19580001fb70e0418003869a23c40002e6fc1fed800000080080000⟩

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
                          (tape_leaf tape sound 31 584 4096 21 (by decide) (by decide +kernel))
                          (branch (a := 2632) (p := 4096)
                            (branch (a := 2632) (p := 8192)
                              (branch (a := 2632) (p := 16384)
                                (tape_leaf tape sound 31 2632 32768 30 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 31 19016 32768 29 (by decide) (by decide +kernel)))
                              (branch (a := 10824) (p := 16384)
                                (tape_leaf tape sound 31 10824 32768 31 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 31 27208 32768 29 (by decide) (by decide +kernel))))
                            (tape_leaf tape sound 31 6728 8192 25 (by decide) (by decide +kernel))))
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
    ∃ d, d≤31 ∧ gstep (tr (row n 537001984)) (cut n+d)=false :=
  finish (q := 537001984) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(31+1) = (537001984 : Nat) % 2^(31+1)) :
    ∃ d, d≤31 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x29
