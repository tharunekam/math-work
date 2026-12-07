module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue13x14
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨24576, 1792, 512, 0x1dc0000180001647ee7c00003c82e49f800021dcdfce000017523f1180001dde19ac000027b2aa4f80000812f2fe00002da7b4e180002f4c225c000012f9cd7f800033288b2e00003ac2a271800019d3d50c000037c1812f8000295f679e00001cb8d981800011b31afc00003993fa1f80001c6a654e00003643ac9180000357af2c000004753dcf80001fe0557e00001163a86180001302f3dc00000f6af8ff8000311e06ae000033097ef180001184848c000029b1abaf80003f2b171e000039e06201800033be447c000011d61e9f80001ba39dce000001810d11800036cc8fac00000a60e04f80000d8280fe00001fdd0ee180003a79305c00002bffaf7f800026c59d2e00003d43cc718000377ff70c00002d9e732f80003456ad9e000028070381800010bf28fc00000ecdc81f800017d5bb4e00000ff40e9180001496752c0000374b0bcf80003f153f7e00000f487e61800001dea5dc00000e04deff8000042cc4ae00001ebb0cf180003e7b368c00003cfbd1af800008ef2d1e000008bc1001800033adbe7c00000dacd49f80000bc36fce000015c82f118000075b89ac0000026f1a4f80001d1562fe00000561e4e180002d58525c000004561d7f80000c05db2e00002347127180001e15850c0000332a512f8000295e379e00000998298180001a96eafc000009b02a1f80003a9fb54e00003f123c91800027a4bf2c00001a2c4dcf80001735e57e000035093861800025c9e3dc00002b7dc8ff80001794b6ae00001180aef1800001cf748c000037ba7baf80001940871e00002c6ad20180002c75147c000028b4ce9f8000372aedce000011b93d1180000c8fdfac00003b6f104f80003dfd10fe00000145dee180000c5da05c00002647bf7f80001107ed2e0000241b9c71800008d2c70c00002d5b632f80000b48dd9e00003f68738180002273b8fc00000010f81f80002b1f6b4e00001a78fe9180003403852c000038dd1bcf80001f698f7e00003208ae61800028e775dc00003b734eff8000066674ae00002d423cf180001e8c468c0000137181af800017ef7d1e00003297800180000d696e7c00001023649f80000fe45fce00001a78bf1180003a1799ac000039f52a4f80001c2d72fe000015fd34e180002750a25c000006304d7f80000c590b2e000009f2227180001a8f550c00002ab6012f80002731e79e00003a5f59818000157e9afc000002e87a1f80002a6fe54e00002e872c9180000a9d2f2c00003697bdcf80001e1ad57e000002de28618000121873dc0000294a78ff80002ba886ae0000392cfef1800009eb048c000009b22baf80002516971e00000e86e20180000463c47c00002c729e9f800009071dce000039b58d11800028850fac00001fad604f8000132b00fe00001e938ee18000029cb05c0000163e2f7f800037191d2e00002c6b4c7180000538770c00003667f32f800029a42d9e00003cfd838180002577a8fc0000279d481f800029db3b4e00000e5f8e918000014bf52c00001e598bcf80002d2ebf7e000018befe6180001cfe25dc00000ea95eff80001f2444ae0000390e8cf180003334b68c0000130451af800006d0ad1e000019a8900180003ec73e7c0000290b549f80001c8befce00000cf5af1180002e8109ac00003ace9a4f80003effe2fe000000fc64e180000690d25c000034689d7f800021f65b2e000010d192718000270a050c000024e2d12f80000e20b79e00002e08a98180001d8e6afc00000c83aa1f80002b9c354e00001b17bc9180002c0d3f2c0000210acdcf80002d03657e00000d43b86180001c2e63dc00000b8348ff80002ad936ae00003dd72ef180000aa4f48c00000a07fbaf80002e0a071e00000143520180003067947c000001a74e9f80002e9d6dce00002758bd11800018c85fac0000243f904f8000379990fe0000081e5ee180000299205c000020303f7f800000b36d2e000023981c71800026bd470c000023b7e32f80002df65d9e00003e33f381800032af38fc000029e3781f800024ebeb4e000038287e9180000e1f052c000022979bcf80003d460f7e00001a192e6180000676f5dc0000242bceff80001da7f4ae00003456bcf180001ba5c68c000035c501af80001bbdfd1e00002c2d00018000216aee7c0000140be49f8000281fdfce00000b613f118000165b19ac000013e5aa4f80000b41f2fe000012feb4e180001483225c00002f68cd7f800017cf8b2e000039d9a27180000ec6d50c00003718812f8000136c679e00001a07d98180003aa01afc0000161afa1f800028e1654e00002c0aac9180002924af2c0000010a3dcf800014d9557e00001286a86180000589f3dc0000096df8ff8000159506ae0000304a7ef18000253f848c000037caabaf8000294a171e00000ebd62018000351b447c0000303f1e9f800027e09dce000002c80d11800019178fac00003673e04f8000168d80fe00003a1a0ee1800003a0305c00001058af7f800029aa9d2e00002a9ccc7180001ba8f70c0000096b732f80001b27ad9e00003de6038180003c3428fc00002f10c81f80003528bb4e00002c770e91800027bd752c00002c720bcf800019fc3f7e00002dfd7e6180003523a5dc00000865deff80002cf9c4ae000035560cf180001e86368c000004bad1af80003e162d1e00000d5f10018000344abe7c00003db1d49f80002c726fce000025e72f118000139e89ac0000093a1a4f800003b662fe0000092ee4e180000d77525c000008971d7f80001df0db2e0000156e12718000002a850c00002c51512f80001f3f379e0000061b2981800021afeafc000017672a1f80002b1cb54e000009f93c9180003c9dbf2c00003c734dcf80003ab4e57e00003ad2386180001204e3dc000016e4c8ff8000366fb6ae00002557aef18000235e748c00000b577baf80002b03871e00001977d20180000f74147c000018ffce9f8000336bedce000035203d1180002f32dfac00000fca104f800015b810fe00000344dee1800014d0a05c00001824bf7f80001c4eed2e00002be69c7180002d8dc70c000030c8632f80001ea1dd9e00003917738180003096b8fc0000150ff81f80001f0a6b4e00000669fe918000280e852c00002cfa1bcf8000006a8f7e00002699ae6180002c0475dc0000385a4eff800037ad74ae000033413cf180002a6b468c00001c2481af8000084a7d1e00001d66800180003a286e7c00003866649f80003b035fce0000219fbf118000142699ac000010f22a4f80000c1672fe00003f8c34e18000348ba25c00001fd54d7f8000025a0b2e000019bd227180001522550c00000557012f80001e82e79e000002685981800011759afc000005e57a1f800039e0e54e000030be2c9180002d422f2c00002fd4bdcf80001e1bd57e0000054f2861800038cf73dc0000361578ff80003b9b86ae0000337bfef180001010048c000021a12baf80001337971e00002197e201800018fac47c000014bf9e9f800027841dce00003ea08d1180000df60fac000008ca604f80002f9000fe000019888ee180003629b05c00003bc12f7f8000025e1d2e00003cfc4c7180002a9f770c000033eef32f80002d012d9e000000f8838180000ca4a8fc000003e8481f8000203a3b4e000023b88e91800014c8f52c00000ee88bcf80001673bf7e00003507fe6180003ca325dc00003afc5eff80002c3944ae0000118f8cf180003901b68c00003f7951af80002aedad1e000016af900180003e503e7c000021be549f80002322efce00003e5eaf11800030fc09ac0000099b9a4f80002170e2fe00000def64e180001c53d25c00003bad9d7f8000233b5b2e00001e589271800027fd050c00002d59d12f80003e79b79e00000857a981800010336afc00001000aa1f80003e07354e00001c10bc91800010b83f2c00003d85cdcf80003cda657e00003b48b8618000340363dc0000023a48ff800013ca36ae00001a8c2ef180001b7df48c00001c7afbaf80003c99071e00000cfe5201800027a6947c000010944e9f80003f246dce00002669bd118000383d5fac0000105e904f80002bcc90fe0000126f5ee180002b4c205c0000376f3f7f80000f8e6d2e000006611c7180002722470c0000291ce32f80001a6f5d9e0000236cf381800016e638fc000014b0781f800011eeeb4e00002a0d7e9180002ab2052c000010dc9bcf80003ee90f7e000015682e6180002769f5dc00003b1eceff80002a0cf4ae00003001bcf180003db6c68c00001aec01af800018d0fd1e0000000000018000⟩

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
                    (tape_leaf tape sound 35 72 512 13 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (branch (a := 328) (p := 1024)
                        (tape_leaf tape sound 35 328 2048 18 (by decide) (by decide +kernel))
                        (branch (a := 1352) (p := 2048)
                          (tape_leaf tape sound 35 1352 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 3400) (p := 4096)
                            (tape_leaf tape sound 35 3400 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 7496) (p := 8192)
                              (tape_leaf tape sound 35 7496 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 35 15688 16384 25 (by decide) (by decide +kernel))))))
                      (tape_leaf tape sound 35 840 1024 15 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 35 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 35 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (tape_leaf tape sound 35 104 512 13 (by decide) (by decide +kernel))
                    (branch (a := 360) (p := 512)
                      (tape_leaf tape sound 35 360 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 872) (p := 1024)
                        (branch (a := 872) (p := 2048)
                          (branch (a := 872) (p := 4096)
                            (branch (a := 872) (p := 8192)
                              (branch (a := 872) (p := 16384)
                                (tape_leaf tape sound 35 872 32768 26 (by decide) (by decide +kernel))
                                (branch (a := 17256) (p := 32768)
                                  (branch (a := 17256) (p := 65536)
                                    (tape_leaf tape sound 35 17256 131072 35 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 35 82792 131072 31 (by decide) (by decide +kernel)))
                                  (tape_leaf tape sound 35 50024 65536 29 (by decide) (by decide +kernel))))
                              (tape_leaf tape sound 35 9064 16384 23 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 35 4968 8192 21 (by decide) (by decide +kernel)))
                          (tape_leaf tape sound 35 2920 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 1896) (p := 2048)
                          (tape_leaf tape sound 35 1896 4096 19 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 35 3944 4096 20 (by decide) (by decide +kernel))))))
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
    ∃ d, d≤35 ∧ gstep (tr (row n 24576)) (cut n+d)=false :=
  finish (q := 24576) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(35+1) = (24576 : Nat) % 2^(35+1)) :
    ∃ d, d≤35 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue13x14
