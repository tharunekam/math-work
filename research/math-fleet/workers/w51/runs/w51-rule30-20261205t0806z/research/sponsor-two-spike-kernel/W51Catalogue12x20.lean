module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x20
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1052672, 112, 512, 0x6c1c040400024ac0e4c9c401c6d0671db001747c4ce014021013542d8002dcaa45c64401ffa2e0da30034914779694002eaa6ec00003369381cdc403fe150201b000300ffbf414002e99eb7980035f2ebb4a4400631f632e30020afc07629403e36e41dc0000cb42e9f1c40087349f85b0034dad97481401a40ba13580032e66c3be4402fc8510b23003b595ec0e94003c0d40f8000316ae5075c40246298279b0032721d11c1402f0be816180010115c4924401a15fbea63001f307113a940302ab52e400016818f2e9c401f86861bdb002b30ed80014022077ce8d80022fd8e56644026419cc7a3001431e627694018b8663e0000192b2fa6dc40369295721b002a63aa6d41401725d4c59800146cf9c2a440188d6930e3001130c5c42940008ca57bc0001dd706c11c40171bd0d65b000d3abc7e8140065522c158001dfdab71e4400c3b84e12300168b207ee94022dc53a18000108a89f55c403c36b6c59b0021020fd3c14026094ee018001f184213244014ddd43c6300066edd9da94010a8975040003a29407c9c401c3ec661db001ef086be0140204b8632d80027a183ac644032115d9da3001c42054969400875e39c0000366a0e2cdc40027ac1b01b0019ab3eaf41403dadcaa798002111ae04a44021de3022e30021ff9f662940331a5a2dc0001171a64f1c401351bce85b0039ca0e4481400beee42358003f66400be44032f9d45b230026d661f0e940092ae33f80002cd718575c40070366f79b000a7a23e1c14031edbe4618002d4f4ed924402aab069a63002605bf03a9402b3907be4000382ec2fe9c40087d5c8bdb0029f482300140305c17d8d800323e78e6644022952df7a3000777def769403452e26e000031261d96dc4010a004021b00136c4cdd41401f0f9395980008756612a44038e6c1e0e30029242e7429401b5712abc0000429d6711c4018a258065b0036775f6e814014c73091580013b85f81e440029b4ed123002938b2eee9402bd3b83180000e4c28655c400614e9359b0034db0d83c140321dffb018001e34d163244006bbac6c63003139cceda94009d2e7a040003cc20c2c9c4016fe8911db000eb9a62e01402fbf6ca2d8000c6886bc64401dac2bada3001f30f9d969402fc509cc00002785903cdc4021fd32401b001c6c2f9f41400ae54697980022504094a44014672892e30033d76a9629400bb24efdc00013f4e13f1c4003e567185b00193d819481401b12eaf358002af6b45be44035cfabab23000898ade0e940200870ef80002f773c675c4010a5e2879b003bfc8ef1c14010c7407618003e4103692440386905ca630021a4adf3a94037d2b8ce400013b246ce9c401dc6f63bdb003aed966001403e905988d8000db19d7664401d453967a300074c144769402d4fedde00000b8d49c6dc402f10b0521b000929464d4140111b8725980028e97da2a4402f4f24d0e30007adb4a42940239b115bc00022e835611c402c03b6b65b001e12c05e814012fc03e158002dbb9711e4401ab350012300196f879ee9402690dd41800009f2af555c4013b24a659b003beb1cf3c14004885600180038dd0173244014bb1b9c630024f9defda940142e2a3040003605581c9c402528e381db003079985e0140046e7152d800014e35cc64400d8831bda3002df26469694024f17dbc00000d66660cdc402ece26501b0000b88b0f41403a1ff20798002c07b024a440021de202e30004a6c18629401bac7d4dc0003e2bcdef1c401199f8085b0025e6e9a4814020fbda4358003f1ac3ebe4402912b27b23003dba53d0e94005aa17df8000310128375c401a6043d79b0025818c01c14028c2c9a6180016a0cd7924401267423a63002211f763a940359b8fde400020550e1e9c402f97d0abdb002a4c08d001401fa10738d8001313cb46644013501157a3003b5f721769401000168e00002dd58976dc402d645d221b003727987d4140385003f598002af6c8f2a4402c8d5680e300293fa594294032411d8bc000227369511c40099158e65b002fab18ce81400813723158001d6f0de1e4402117433123003db92e8ee9402d14fc51800014f3c5c55c403ef590159b0034f95e23c1403442e6d018000d56980324401778bdcc630025be618da9401b648ec040000eb60ccc9c401989f3f1db000bca7a4e01403672d3c2d800332caadc64401873b08da3000b71aff96940022f3e6c00002000679cdc40173b67a01b0025b4533f414022c8113798003e313634a44024af89b2e30034c53cf629403176e29dc0000d787b1f1c4037930f785b00034ebff4814006650f9358001a1923bbe4401e4b188b2300035ea440e9402b855b8f80001cd9bb875c40104ac0a79b001888ea91c14039f885961800003ce8c924400019f86a630021652f93a9403c59abae40000c3f1dae9c4020adb39bdb003de4890001400295ab68d8000a69a2d664400d666847a30013f94aa769401c97cbbe00000cc7c026dc4034c992f21b002a2d52ed414019d43f45980019e05c42a4403c9d4fb0e3003d51944429402ed79bfbc00008ea35411c40322289565b00049cdffe81402a5a414158000e9313f1e4401b58c361230001a9b6fee9401751b1218000223e09755c40065ff1459b003df4fb53c1400471546018002c74da93244025cddebc63001298141da94034e61fd0400014e3e0fc9c40157e35e1db002b775a3e01400f614cb2d800033b0f2c64401a1da61da3003df87ec9694014c35a1c000015d137acdc402a928d301b0000af1e2f41402e1a7e27980022201484a4403c000aa2e3001fd51fe6294035ad9badc0002946eacf1c400bd7cd685b000806a0c481401073dda358003dec9c8be440122b6fdb23001bd60c70e9403d4768bf8000260baad75c401d1209779b002bd41561c14037f14cc618003293095924402e4a341a630006505283a94038ac653e400005e8ce7e9c401495b10bdb0012177ab001402cfb4158d8002cc78f6664403e2bd177a3000d05d3776940202c3dee00001e267d16dc40079ef3821b002740335d4140333f791598003e07a992a44021da7f60e300132308f429400e716e2bc00034e832f11c40054e6d865b0030e3f2ee814037098c11580027b10001e440020a9e5123001a3fc66ee9401e1944b180003d071be55c4031fbcab59b00152f1303c1400ec81d3018001b5f35e32440388116ec6300071c726da9401301f7204000223c1aac9c40049aa891db001bcc76ae01403275e622d800289c283c64401417442da3002226205969400e1ac24c00001da1ecbcdc4038ca3fc01b003750c31f414018603b179800112ad814a44006a73712e3003f108a16294003ec7b7dc000285b62bf1c401c8218985b0011bc2414814011bc9a735800187265dbe4401011e92b230031548960e94012a3de6f8000091877e75c4029120a079b0009d5ff71c14032b37ff61800119183e924401f15534a63002a17e173a940072e654e400002aba24e9c402df220bbdb003d90cae00140115f4508d8001c978af6644000168de7a3000acd74c769401c11dd5e00000c1aef46dc40037e9cd21b003d718ecd414038e205a5980037ca5222a4403bc78850e3001b44de24294025c435dbc00002558de11c400001cd365b0039b439de814002f11d6158002cd45d91e4401540028123000162b31ee94014fb66c18000301665d55c40319b06e59b0034ec2473c1403d59f38018000b73fdf324401b98c21c63000c1b5d7da9403146d8b0400033a0589c9c4022c32a01db001f52b0de014010ac91d2d8000b970d4c644022594d3da300168824e969400bc0bb3c000037e2288cdc40347d16d01b0023bce58f41403a476a87980011d785a4a4403141ce82e30018258b0629403fe189cdc00007d0d76f1c40161ee6885b003159222481402ebc5ac358003b4a1b6be440021b46fb23002a0f2050e940180c8d5f80001abd51b75c401a9bce579b00197cb481c14008689b261800237a10f924401fdc01ba630026871ae3a9403a04805e40000493429e9c403fb1ae2bdb003ea9ac5001400c8926b8d80010cde7c664401ca963d7a30032d51597694024edf80e00003d07a0f6dc402a8b1fa21b00363569fd4140134e7675980016114372a440000bd000e30027b75414294034a8a10bc00025347ad11c4019db8b665b000955334e8140324bcbb1580028c51661e440073eb4b1230008d73a0ee94020cccbd1800039d1aa455c4034230a959b0033b9e2a3c14029aae35018000108b28324400095dc4c63000acdab0da940000000404000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 26 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 26 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 26 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 26 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 26 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 26 456 8192 25 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 26 4552 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 26 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 26 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 26 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 26 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 26 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 26 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 26 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (branch (a := 1000) (p := 4096)
                            (tape_leaf tape sound 26 1000 8192 21 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 26 5096 8192 23 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 26 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 26 2024 8192 26 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 26 6120 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 26 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 26 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 26 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 26 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 26 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 26 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 26 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 26 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 26 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 26 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 26 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 26 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 26 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤26 ∧ gstep (tr (row n 1052672)) (cut n+d)=false :=
  finish (q := 1052672) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(26+1) = (1052672 : Nat) % 2^(26+1)) :
    ∃ d, d≤26 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x20
