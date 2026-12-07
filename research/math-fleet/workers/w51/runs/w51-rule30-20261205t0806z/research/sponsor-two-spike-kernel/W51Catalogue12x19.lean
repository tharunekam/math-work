module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x19
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨528384, 112, 512, 0x3647d820400025f6efac9c40197e0f91db00158eedae014020e14b22d8002ce83b3c6440178dcb2da3003a47215969402614414c000019879dbcdc4005a814c01b0028e9c61f41400e84ce17980001232b14a4403283ce12e300173d0f162940271d3e7dc0000810efbf1c4023bcab985b0028ed6d14814005ed29735800099298dbe4403785042b2300305c6e60e9402b05e96f8000142290e75c402344b9079b0015719871c140393a20f6180019cc0ae9244016d59c4a63001863d073a9400d51ac4e40003f74f34e9c4021fc09bbdb0009c867e001401d664c08d8001f7f7ff664401db336e7a300033ae9c769400aaf745e00001e803c46dc4036ee6bd21b0032f0adcd41401397bca5980021be1b22a44017c49950e30022a39324294003f676dbc00008ffdce11c4019eb0a365b00173fdede814027d80061580003f28891e4401727f18123001837121ee94005457dc180000590c6d55c4010e787e59b003a6bf773c14008beba80180013a3c6f3244021e36b1c630028fc467da940392e43b0400003e5a59c9c4005473901db00054dcfde014011d7ead2d80003482e4c64400a94d43da300131b73e9694017df963c00002484138cdc401a1647d01b0020b3a08f4140279d27879800087306a4a4400cdb8182e3003dbcdc0629403ed0bacdc0002bc0546f1c4039cfc9885b0006c15f24814008fc7dc3580021fe806be4402ac597fb2300259d0f50e940216fec5f8000271952b75c4023ab39579b002f02fd81c140200d2e2618002a3697f924401d9e7aba630002ee95e3a94002b5615e400013c1bb9e9c402829252bdb003e75d950014021044db8d800371384c6644030ee6ed7a3002f73c69769400979a70e000034c9a3f6dc4032fe56a21b0009b612fd41400a9dff7598002d7d0272a4400aadaf00e3000f182914294002248e0bc0000a8975d11c40100998665b0038675a4e814002387cb158001432e961e4402e4e6fb123002005ef0ee94024c724d180003f998f455c403e8ded959b0005fb29a3c140259dee501800201bb98324403f265f4c63003eeb6e0da940200b674040003e06654c9c401ed97971db001e8e0bce014023f89442d800074b755c64400bdd810da3002d17367969400b79cbec00001207231cdc401f235d201b00037c34bf414027e497b7980015a242b4a440118a1532e300152d497629400ed2e31dc00003645b9f1c403c045ef85b0023c782748140274f6d13580031a73f3be4403b3dae0b230024bd99c0e9400bde910f80003fad88075c4021ed37279b0004d52a11c1401c5e6d161800232fd1492440241b8cea63003f5fe413a9402614be2e40002314ce2e9c402d88cf1bdb000d95bc8001402892bde8d800048f7756644038efc5c7a3001664572769402e53173e0000174294a6dc4020eb06721b00090a6d6d4140096137c59800040e52c2a4403db51a30e3003cdcaac4294026fd1e7bc000347d19c11c4039793fd65b00081dc37e814032cd51c15800379bb671e4402bad69e1230020bebd7ee940059e72a180000ac3caf55c40336dfdc59b002d5cecd3c140149bebe018003c432d13244013ff9f3c63003257a29da94011b9d2504000185e417c9c4000dc8761db0031631fbe014018207932d800226a40ac64402dcf849da30038d3124969400390189c0000041e892cdc4014866cb01b000c470faf4140329149a7980019505504a4402ebd4d22e300384e406629400fed092dc00018a6c94f1c40301d73e85b000ba27d4481401511bd235800071a410be4401ca4075b230011e7eaf0e9401d3f683f800025a6f1575c4004240ff79b0002272ee1c14023e80f4618001f252fd9244037cc9d9a630024b80603a9403a8fc0be40003b0697fe9c401438058bdb001e64ef300140268fa2d8d800380f8be6644035cbb2f7a3002726cbf769400d03976e00002f03e096dc4028fcb5021b003d0867dd414004774c95980030f35512a4402ede8ce0e300367e77742940275c71abc0003402ab711c403d455f065b000be76c6e81401d5bf79158003731fc81e44035de67d123003f5f65eee9400292433180002b1441655c403c3444359b0008dae683c1400ad3b6b018003a968a6324403844276c63003dda65eda94006d152a040001d1d032c9c4013e96c11db0021ce032e014019fde3a2d80006ba37bc644030fb86ada30036231ad969403d4670cc00003e4a0f3cdc4025b783401b002e29c89f4140123afd9798003e371594a44011d1bf92e3000a23cd9629400c70d9fdc0001cebce3f1c4008dcb2185b0015c27a94814034ef13f358001ef4575be4403efbb8ab230006f290e0e9400a84a5ef80003868cd675c400dcf6b879b002028f7f1c14012209176180008d3846924402726d8ca630016e9a2f3a94020e73fce400008d3f5ce9c401f5d153bdb00358fe560014028602a88d800316d6e7664403e1fc067a300180c57476940117f5ede0000138a84c6dc40129bc1521b003cf8a34d41402c7dac259800262f7aa2a440074d0fd0e3003a4bc7a429403fc1585bc0002b19e2611c4023a803b65b0009f7f15e81403848a4e1580038647011e44037aca90123003aa1d49ee9402b747c418000333a2a555c400641f5659b000d2e35f3c14021742900180002e6007324402990789c6300394ebffda9403b49b73040003d43d71c9c403c86e281db000f1b455e01401d450452d8000a90f0cc6440238732bda30016a8c16969402d2aaebc000009c80f0cdc402ad711501b0032413c0f414011b5950798003c316d24a4402a57c302e300041cc88629400befa84dc0001fa650ef1c4002e9a5085b00233d5aa48140365e5b43580008804aebe440200e097b2300363676d0e94017a8a0df80003a34dd375c400e076ad79b002fc9db01c14020a512a6180007df1079244029a53b3a630020ea6e63a9403276b8de40001c44691e9c40246e39abdb0016af0bd001403235ce38d8002a57a24664401eb1a257a30006131f1769402bd6ab8e00002edef876dc4031ed6e221b0039c2197d4140380ef0f5980033f77bf2a44033d0d780e3003355a29429401ecd4c8bc0002fd698511c40347f3de65b001d5b1fce81401a81c73158002339bce1e44030c31a31230038fa2d8ee940102a155180002ee122c55c4016f855159b00004aa323c1403f3361d018001ee7e50324401ecc6ccc6300258b4a8da940223897c04000207959cc9c40240512f1db000763274e01403d8844c2d800003715dc6440066bed8da3000dc270f9694033863d6c00002a7f269cdc403ce288a01b00023ee23f41400fd7f23798000e8ef134a44000628cb2e3000e17cbf6294036250b9dc000169e601f1c402ea406785b00186296f481401717069358002c30a6bbe44030f04d8b230010cc9940e94022ff0c8f8000042b44875c4035b0b9a79b003da0a791c14022eea69618003f8097c924402e8a756a6300290fcc93a9400348aeae40001e8a62ae9c401c9d2c9bdb0025a3420001403b5c7468d80009b2e9d6644028ada747a3002232a1a769403fcf1cbe00001d22b926dc400d5407f21b000338dfed414020f89a459800075b5542a4400557beb0e3001e85e5442940188416fbc0000a17f4411c4014492c565b0033bb3efe814020818041580012bf44f1e4402a33e8612300183c59fee940180c6e218000215ec4755c400bd3d4459b000c07d653c140364dab60180021db1b932440344cfbbc63002b68bd1da940371198d04000236c37fc9c4018eb96e1db000711e53e01402568edb2d80032dd362c6440205e551da3002c010bc969400948271c00000323a2acdc4010452a301b000fc0ed2f414010cd4b27980013aa8984a44008bd79a2e3002db20ee6294037744aadc0001c9fffcf1c4020e604685b003b968dc481400355aea358000ae9738be44000425adb2300026d1570e94035b141bf8000280bf1d75c4036555e779b00359a7261c14031575bc618001359e65924401cc0f51a630011b61983a9400150d43e40000a3e9d7e9c4009c0560bdb00258f4db001402fb0ca58d80019163e6664403a7f0877a3000400dc7769402a9786ee00003f7fba16dc400001b4821b000f72ce5d41402220c41598000684f492a4402d0e3060e30000acb3f42940026dbf2bc0003ba625f11c400c53f4865b001b75bfee81403dbb411158003e968901e44027b2b55123002a0c076ee94020bbc5b180003c0514e55c402edb99b59b000a92a203c14004757e301800365c44e3244035c63bec63003eca7d6da940000000204000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 23 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 23 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 23 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 23 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 23 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (tape_leaf tape sound 23 456 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 2504) (p := 4096)
                            (tape_leaf tape sound 23 2504 8192 21 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 23 6600 8192 22 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 23 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 23 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 23 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 23 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 23 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 23 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 23 1000 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 3048) (p := 4096)
                            (tape_leaf tape sound 23 3048 8192 23 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 23 7144 8192 21 (by decide) (by decide +kernel))))
                        (branch (a := 2024) (p := 2048)
                          (tape_leaf tape sound 23 2024 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 4072) (p := 4096)
                            (tape_leaf tape sound 23 4072 8192 21 (by decide) (by decide +kernel))
                            (tape_leaf tape sound 23 8168 8192 22 (by decide) (by decide +kernel))))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 23 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 23 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 23 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 23 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 23 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 23 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 23 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 23 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤23 ∧ gstep (tr (row n 528384)) (cut n+d)=false :=
  finish (q := 528384) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(23+1) = (528384 : Nat) % 2^(23+1)) :
    ∃ d, d≤23 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x19
