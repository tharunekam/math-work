module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x26
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨67112960, 448, 512, 0x1fbb100040003fe26e02d80020cc352c00001d99ce77980003c7b3ddc00011a4c7d358000530cbcf80000fa9225618000f2cd1ee40002d78ea28d80012337f7e000037ccdb8598002d5be63bc0000a6fb68158003fad3e618000175134a018001b409690400039368bf2d800094065dc0000183fe2e7980024e153edc0000d5c57635800091a9eff80002a5df686180017909ffe4000287f2018d800060484ae00003b06fb55980011595a6bc00026d92ed1580031d34cf180001f89d1701800018966604000043ce262d80030fcf68c0000285798d798002f7a18bdc0001a6c98b358001a6511af80000333f0b6180005ee468e4000077b49c8d80017f06d1e0000332f5fe598001ac9639bc000026ec921580028865001800021f669c01800332a7e70400001850612d8000c9cfe7c0000145e90c79800064f710dc00031c5ad8358003bdb149f800023540fe618000c72071e400003a69478d8001ce22fce00003f43d0b598002d9c28cbc000331e0bf158002de3ef1180003a82a49018001782e680400024c88c82d8001e3d49ac00002e741df798000e821b5dc0003c86c85358002564da4f800028ac69d61800375d6d6e40003433f9a8d8001b57a2fe0000069df4059800249384bbc0002967a1015800043aa4e1800035a5482018003c50a41040001a10ad72d8003c3c925c0000167ac867980000b1f46dc000175e2ce3580000a1dd7f800029dd8e06180014100b7e400025baa698d80023ff1b2e00002582b1d598002d456cebc0001105b05158000f57527180002ddf51f01800063c20e04000126e08e2d8002cd8c50c00000691275798003a7feb3dc0001773b63358003e29912f80003d84ab361800197e990e40000e28e348d80004f0779e000033413165980029cce71bc0003d4853a158001ac56981800009c6ee401800263094f04000389f8892d80038a7aafc0000062c944798000828fd8dc00036f0050358002620ea1f80001b364b6618002e543a9e40002219adf8d80025f2f54e000018f2c735980005bdc24bc0002f7b8c71580034ce7c9180002a06251018003b648e00400017005002d8003af9ff2c00000c6e207798001a6abdddc0000e7481d3580028fe8dcf800004f6cc5618000fac43ee40003b7d1028d80014e1257e00000621198598002c93e43bc00017539c815800372ff86180001314fea018003ea21090400036bfa5f2d80013b723dc0000158158e798003c887dedc0002eccb16358002d8688ff80001880e88618003516adfe40000a3ac618d8003e3576ae0000218b215598003fbe106bc0003cc998d158000ef5eef1800027589f7018002b3bac604000001ae862d8001da9348c000034ac4ad7980029b962bdc000068bf6b3580024103baf80002bfd56b618001385808e40001640ebc8d8000c56c71e00000fd329e598003cde819bc0003e3edb21580018cc920180001f0463c018001c9acc70400027fe1c12d80027a6547c00001b5192c798001bfe830dc00020c7df835800179f0e9f8000184b49e618000c935d1e40001bd18678d800133cadce00000a02e6b598000a8a1acbc0002c6dc5f15800063a7d11800032ef9690180024d5b480400010fdae82d80021fe9fac00000775dff798003ff40d5dc00025b00a5358002ee7504f80002f2f0fd618002ee53b6e40000ab043a8d8003effd0fe0000387a66059800174f9abbc0003ea79b0158003a099ee180000cea0e2018002cf5321040002a85ff72d80028aa605c00003d8abe67980016b4ea6dc00017b0d6e358003dc3ff7f80002e4654061800216ac97e400017d25498d80022362d2e00000364bbd598002fab1eebc00037b0e251580008cadc7180000ca7a7f0180032775ee040001cd5fee2d80028dc070c00002bcc4d5798000eddf53dc00007b3a43358001068a32f80003fb1693618003325770e40001b828948d800099a1d9e000038bf1b65980006a7011bc0002c382da1580029c7338180001face84018003fbecef040000f8afe92d8002bf578fc00002a1afe4798000dfb338dc0002b0a730358000ae3381f800015df256618003740ec9e4000376163f8d80003d02b4e0000324f3d3598002028c04bc00011ee1271580035173e918000240fe71018003a4f6000400024a9be02d8002fff452c0000257cde779800100683ddc0000a1f57d358003226dbcf80003916525618001d1be1ee40000c4dba28d80022cacf7e00003316cb85980038bf363bc00038d6668158000a376e61800019a104a0180024f4a6904000003afbf2d8000b8435dc0000245792e7980025d0c3edc00023cfe763580036790eff80003ed1c686180035624ffe40001045b018d80035df34ae0000375bcb559800147c6a6bc0003223fed1580028e9fcf180002113817018001607566040001c593262d800354f868c00001dfea8d798001b9de8bdc0003c5808b3580039a2c1af8000150de0b618001362b68e4000345079c8d800323d3d1e000032b08fe5980022c1139bc0003da4792158000a54c0018000030159c0180031a10e7040000e8f9612d80014602e7c00001438c0c798000d03810dc00030f3dd8358000aaaa49f80001b227fe6180017fb571e40003bbca478d8002cac1fce00001a1b80b598000867f8cbc0002da0bbf158003c36ff1180000e24d49018003bf0168040003a65fc82d800134ad9ac00002a9bedf798001f7b8b5dc00011f53853580030ed6a4f80002052b9d6180035233d6e4000165989a8d800187232fe00002d04c405980033d314bbc0000432b101580000ec74e1800020a4d82018001c55d410400038439d72d8002b9fe25c00001993b8679800091a646dc0001670dce3580010210d7f800002007e0618001cf8db7e4000070c1698d80031fdcb2e00003f1781d598002dfb3cebc0000e3ec051580003a6627180003d3b61f01800130c90e040001dbf98e2d80014ad150c00002946b757980032859b3dc0000807a63358002f6ec12f8000079f1b3618001708690e400030b23348d8003e37279e000039b9816598000dce971bc00000a763a1580006311981800013fdbe4018001215e4f040003992b892d8001e6f5afc0000278324479800274a2d8dc00012591503580020233a1f80002b7abb6618002ad8aa9e400029edddf8d800190c254e00000b14573598002add324bc0002501fc7158003dd4ec91800016ba351018002acfbe0040001b03e002d8000daf6f2c000008a4d07798001441cdddc00007b3f1d35800345afdcf80001ed1bc5618001e0253ee400015e0e028d800267e957e00003b94698598000987d43bc0002c1ccc81580036916861800004f1cea0180004fb809040000a6855f2d8000b8eb3dc00001bab08e7980035908dedc0003a42a16358002113b8ff800010e838861800174c3dfe40002e7ad618d800374546ae00003e9ed15598000f3f206bc00010e5a8d15800381ebef180001a948f70180006115c60400007b45862d8003e8ec48c000008521ad7980021ca52bdc00010d626b358000f0a6baf8000008746b618002f8af08e40000d0b7bc8d80027f1d71e000021b899e5980033f3d19bc0003b1e4b215800166a220180003c4333c018002152bc70400029b5ac12d80000a5847c0000139842c798002c28530dc000179cef8358001e645e9f8000377c59e6180026f6ed1e4000011b1678d800327bddce00003a6776b598000fc36acbc00018bdf5f158002971cd1180001e0ac69018000c7a8480400027aade82d8001818cfac00001ca12ff7980025963d5dc000127aba5358001886204f80002bcf7fd6180032cf8b6e4000353b73a8d8002d1f40fe00003f1db6059800046d0abbc0002b2c2b01580018814ee180002abe1e2018003041421040000056cf72d80031e4f05c000030344e6798002a4a3a6dc0003957a6e358001d4e6f7f800017bec406180008f6797e400017daa498d8003b20dd2e00002564ebd5980003bb8eebc0000fc0d2515800131f0c718000010817f018000bd7aee0400003b52ee2d800074db70c00003244bd5798000907253dc0003a02743358003f71b32f800030e1d9361800361d270e400018faf948d80022586d9e00002f62eb6598000c34311bc00022027da15800074f438180001d10584018000ff03ef040000a9a6e92d8001b6a68fc000006218e4798001b6a638dc00021d2c30358000b3e081f800020dcf566180005733c9e40002221b3f8d80021eafb4e00001f43ed3598002afb504bc0002089427158001281ce918000374ef7101800000010004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 29 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 29 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 29 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 29 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 29 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 29 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 29 4552 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 29 12744 16384 25 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 29 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 29 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 29 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 29 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 29 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 29 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 29 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 29 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 29 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 29 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 29 6120 16384 23 (by decide) (by decide +kernel))
                              (branch (a := 14312) (p := 16384)
                                (tape_leaf tape sound 29 14312 32768 26 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 29 30696 32768 29 (by decide) (by decide +kernel)))))
                          (tape_leaf tape sound 29 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 29 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 29 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 29 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 29 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 29 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 29 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 29 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 29 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 29 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 29 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 29 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 29 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤29 ∧ gstep (tr (row n 67112960)) (cut n+d)=false :=
  finish (q := 67112960) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(29+1) = (67112960 : Nat) % 2^(29+1)) :
    ∃ d, d≤29 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x26
