module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x06
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨80, 112, 512, 0x3e74e000014007159268d8001f27bfd664402b476947a3002c70aba769403c686abe00001b838b26dc4028ba09f21b00348c91ed4140307b4445980034b4bb42a44027bc10b0e3002778534429400bee24fbc0003e36ca411c40163f5e565b002625a4fe81400fbbb641580035f7c6f1e4402d09b2612300003203fee9400a6ba021800009dcf2755c4016602a459b000bc4e053c1402152456018003757619324400bbeedbc63003bddcb1da9402dae32d0400034f2e5fc9c4021babce1db003840cb3e014016ce93b2d8003343982c64403b9fcb1da30036815dc969400019b51c0000125de4acdc402061b4301b00203b832f41401de4d927980033967784a44029b42fa2e300163c58e6294034caecadc0000ac6fdcf1c40071316685b0022fa9fc481400ae7a8a358003e0a658be44038f0e8db230035a30b70e9402c6a93bf8000360eb3d75c40292174779b001d2e6861c1403f5c91c61800203394592440027f271a63002bfa1f83a94031c10e3e40000d7c1b7e9c403767f40bdb002a0ae3b0014021fa4058d800274e2c6664403987ca77a300095dea7769401141e0ee000005b49816dc40209eaa821b003682705d41400fcd9a15980016dd5a92a440104c9a60e300133eb1f429401d92152bc0003b7f37f11c401c5a7a865b00104155ee81400ae4b311580017b47f01e44010d3d75123002e79f16ee9402cd99fb180001f54d6e55c400c808bb59b0031284003c1400466b830180038e96ae324403eca75ec6300224f1b6da94005d28a20400001700dac9c400eb94991db00269db3ae014025f79122d8000a85a53c64401aaad92da30004afaf596940370aff4c00002a171bbcdc4002d782c01b002c15f01f41401b16801798002bd26d14a4400fb25812e30013b3b11629403f9dd47dc00006b819bf1c400e8291985b003331db14814039b0d7735800004786dbe44012a7862b23002f192460e9403c1a3f6f800004c35ee75c403e4513079b00299a5a71c1403a47aaf6180002511ce924402b5cce4a630008f73673a9403531fa4e40002c76294e9c403b464fbbdb003db2fde0014008ea9e08d800161129f6644013d4b0e7a3000d35efc7694026dda25e00001b364646dc400b403dd21b00159eb3cd41403deb0aa598001dda7d22a44026924f50e3001289c92429403be594dbc0003dfc06e11c40070a5c365b0014b8acde81402fce8a61580038691a91e44026970f8123001282bc1ee9402b4a8bc180001f86d8d55c401a8b91e59b00346da573c1401d1cac80180007bf80f324401c085d1c63000193647da9400adc51b040001331439c9c4005317301db0035d255de01403347dcd2d800092fc84c644030d9b23da30002c7dde969400fba683c00003fe2f98cdc4031359dd01b002ff7168f4140106bf18798000e827ca4a44001243f82e300133d3e06294000cb38cdc0001cebe66f1c40354d23885b0014b43d248140327f3bc358000f8cf26be4401ba0adfb23003f200150e94007d1ba5f80001dffbcb75c4008d6e3579b000067d781c1402135d42618000d21edf9244031e918ba630030c11fe3a94022241f5e400005abc19e9c40034a232bdb002ed1675001403b9cdbb8d8000d2d4ec6644018f06cd7a300059b3c9769403a745d0e00002350edf6dc402bf808a21b0028defcfd41401525b97598003e0a9c72a440311c7500e3000638f714294024be980bc0003de70fd11c40160e6a665b00231a904e814024ae0ab158000d66b361e4400b51f9b1230016eb910ee94018555ad1800001f685455c401cb9ab959b000b72f7a3c140064b8850180009dbd783244002f0954c6300135c5c0da940399ed54040001ee7034c9c403baf3b71db003c8165ce01403ec05e42d8001e937f5c64401df1830da300387db079694013be9dec0000248e1d1cdc403c7d17201b001ae046bf414011b7e1b7980028c7f4b4a440354d0b32e300109d0376294003b4a91dc0002f5fd19f1c402079ccf85b003fb3bc748140014e4b1358001aeba93be4401f33900b23000beec3c0e940188ad70f80000ec8aa075c4001ce2d279b003fe13811c1403c8b331618000b467f4924402710daea63002b801e13a940147c6c2e40002006b42e9c401f51d51bdb0028845a8001402046b7e8d8000962b15664400c7ea7c7a30011cdbd276940140fe53e0000122fa2a6dc40318370721b000943036d414035bd2dc598002bd00cc2a44010b27430e300197890c429403019347bc0001ce20bc11c40327069d65b0036a2e17e8140002d4bc158003e893c71e44012fa23e123001ed22f7ee94009130ca180003e35a4f55c400f4e27c59b002e8caad3c14022863de0180027eda71324400d2a113c63001944209da94006aafc50400005e5e37c9c40280f3961db0039646dbe014005c91f32d8000df5eaac644013666a9da30003119c49694014cb8a9c00003760932cdc403944cab01b00298db1af41402588dba798002209eb04a4403d026722e300329422662940095cf32dc0003f9e334f1c403e3a21e85b0039a87344814008f2c32358000bf3ff0be4401e3c255b230020803cf0e9401b1e423f80000b967b575c402edf49f79b003e9644e1c1402df795461800254141d924402055279a63002846f803a940365fa6be40000836fdfe9c4005fca78bdb00050ca530014001da60d8d8003e2d89e66440039d38f7a3001bee21f76940313c116e000002e7c696dc40314b03021b0020fce1dd41400a969e95980008fb1b12a4401f690ee0e3000076617429402cb2bfabc0001878d9711c40025315065b0018730a6e814023c0cd91580023c17281e4402a1c09d12300298ce7eee940268a9131800014e807655c400964ee359b0027ecb483c1402873d4b018002107c463244022da7d6c63003cff13eda9400b3030a040000135012c9c4016dd9611db000bc7212e01402b6eb9a2d8001162c9bc6440251ac4ada30039f894d969403e5252cc000006d62d3cdc402f9b41401b003dfaf29f41402399a79798003e204794a4400695fd92e30034020396294020c8a3fdc000017afc3f1c400c17e0185b00307abc9481402c47edf358001406395be440118ee6ab230012d13ee0e94002ac3fef8000187a57675c40102fc1879b002682a1f1c1402bcae37618001e1e4a6924400d6542ca63000e2dacf3a9403afa0dce400032e887ce9c4038126b3bdb00048f6f600140204d0c88d8002195fc76644004f32667a300285a51476940323204de00000a0342c6dc403fa1a7521b0032aaf94d41400a879225980036bac0a2a4402f8369d0e3001f0729a4294033b0425bc0002265f0611c403f647db65b0012a6835e8140186a7ee1580029808211e4402a8e0f01230038beea9ee94010fa26418000101258555c400356cb659b0021239bf3c14028c4970018003590367324402b745e9c630004f641fda9403afdb930400031630d1c9c403dbd1c81db002139f75e01402eb87252d800383002cc64402c356cbda3000373df6969402ea424bc00001de0510cdc402c291f501b002e45520f41401d6b8f07980006b3f724a44033829102e30020a6c68629403cabfa4dc0003c9bb2ef1c40283bc7085b0033f37ca481400721dd43580031b590ebe4401032177b23003cdc28d0e94038c602df80000e69d7375c402b22e4d79b000a2f9501c140195f44a61800349fc679244031b3c13a6300227d2063a9402d3a6ede40003aaa6b1e9c4031563fabdb0039990dd001403ff1c038d8002c03e44664402fffec57a3002edc191769401ab2718e000023055276dc4013c978221b00374d237d414000cbeef5980021cdc1f2a440259d6580e30007c5d09429400d709e8bc00035d926511c403b6057e65b0036e271ce81401a9e553158002ada2ee1e4401991c031230038d3678ee9401ec217518000017718c55c40155ff7159b0005ee0123c1403db49bd0180009f4930324402d7f9acc6300212fc08da940098dd5c040003d7ed3cc9c40079e94f1db003ee2b94e0140350b1ec2d8003b3d67dc644027e51f8da300057dd6f969401bdfc36c0000330eec9cdc4039a852a01b00198a0c3f4140356774379800118f5b34a4400ac886b2e300110c61f6294019db7d9dc0000e1b5e1f1c403f957c785b00249dc0f48140209a7093580001f740bbe4401ebfa38b230024c95740e9401072628f80000472e6875c4007a753a79b0032a13591c1402adfbc9618001f2541c924403564636a630029061a93a9400693a4ae40000203b4ae9c400ccdae9bdb00000000000140⟩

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
                (tape_leaf tape sound 25 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 25 72 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 25 40 64 6 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (branch (a := 24) (p := 256)
                    (branch (a := 24) (p := 512)
                      (tape_leaf tape sound 25 24 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 536) (p := 1024)
                        (branch (a := 536) (p := 2048)
                          (tape_leaf tape sound 25 536 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 2584) (p := 4096)
                            (tape_leaf tape sound 25 2584 8192 21 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 6680 8192 22 (by decide) (by decide +kernel))))
                        (branch (a := 1560) (p := 2048)
                          (branch (a := 1560) (p := 4096)
                            (tape_leaf tape sound 25 1560 8192 25 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 5656 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 25 3608 4096 19 (by decide) (by decide +kernel)))))
                    (tape_leaf tape sound 25 280 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 25 152 256 12 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 25 88 128 9 (by decide) (by decide +kernel)))
              (branch (a := 56) (p := 64)
                (tape_leaf tape sound 25 56 128 9 (by decide) (by decide +kernel))
                (branch (a := 120) (p := 128)
                  (tape_leaf tape sound 25 120 256 12 (by decide) (by decide +kernel))
                  (branch (a := 248) (p := 256)
                    (tape_leaf tape sound 25 248 512 13 (by decide) (by decide +kernel))
                    (branch (a := 504) (p := 512)
                      (tape_leaf tape sound 25 504 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1016) (p := 1024)
                        (branch (a := 1016) (p := 2048)
                          (branch (a := 1016) (p := 4096)
                            (tape_leaf tape sound 25 1016 8192 21 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 25 5112 8192 22 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 25 3064 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 25 2040 2048 18 (by decide) (by decide +kernel))))))))))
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
    ∃ d, d≤25 ∧ gstep (tr (row n 80)) (cut n+d)=false :=
  finish (q := 80) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(25+1) = (80 : Nat) % 2^(25+1)) :
    ∃ d, d≤25 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x06
