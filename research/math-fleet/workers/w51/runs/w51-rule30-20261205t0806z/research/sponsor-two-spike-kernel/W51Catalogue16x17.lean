module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue16x17
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨196608, 896, 512, 0x2ce8000c00003f84983dc000042e6a2f80002444360e40000635989e00003064721bc0000406aa818000204487f04000160831fc000014d6508dc00029abe11f80000a0ee19e40000a70f64e00001e246f4bc0000af6df9180003fdab3004000000cca2c000018dcfeddc0001e50dacf80002e580cee4000125bdc7e0000174b773bc00034125b6180000a314b9040001198a0dc00001b65baedc0001c8a57ff800017542afe40002f1809ae00001b22236bc0003034a7f1800038b571604000160cef8c00003ccec3bdc0002c07d2af80002110e58e4000248f9a1e00003eda629bc0000a3f4b0180003b6d697040003958957c000037c4880dc000348cfb9f800017e7f81e4000299f44ce0000397de1cbc00032e9bc118000258d478040001984c0ac000036a05c5dc0002867cd4f800001507a6e40001830effe0000054e27bbc00017a2e3e18000020b4310400030d21d5c00002e73176dc0001706ba7f80002d2f187e4000055e182e0000181a7febc0001278bb718000370fe1e0400014c2da0c00002cf0363dc000305dd02f80001068c80e40002ca3329e000018090c1bc0000b4ba88180002eeb0df040001533dbfc00002e2ac68dc000322bd31f80003cb5479e400033d0c04e00001ffdcd4bc00003426d9180000173450040001aec182c000015bc88ddc00002b884cf800030dbbeee40001565a67e000014f6353bc000253cf5618000081ce590400000781edc00002c4704edc00031d6b9ff80001b59e0fe40003c4a5bae00002cc8896bc00012d00df180003f90a360400023783d8c000019f081bdc00024ce00af80003d7b538e40000a15281e00000e7e809bc000319f590180003e2e73704000253b577c00001068920dc0001833f19f8000042fea1e400017ab4ece0000272ba3cbc00003be4e1180003d32d5804000286d26ac000036099a5dc0003b99174f8000007f446e4000368eb5fe00002addb9bbc0000df231e180000dd7451040001ccbef5c00003ae6916dc0002413a87f80000d6a327e400019793e2e00001f445debc0000771957180002b037fe040002bd7080c00002ff0d03dc0001c61d22f80003346fe0e40002443d09e00000a5c6a1bc000364a72818000041e7ff0400033c429fc000029aba88dc000348e391f80000de2699e40001a7a5e4e0000042c174bc0003164879180001366eb0040000d7c822c00000e71e6ddc0000f8b82cf80001444e4ee40000288b47e00000271ff3bc00010a363618000388b53904000133d18dc000029e4a2edc000168d4fff80003847d2fe4000384ab1ae000020831b6bc0001ab56ff1800002fac96040000c57a78c00001be98bbdc00027ddbaaf8000231cfd8e40000fdb221e00002f8dda9bc00008f52301800005ac5170400023573d7c00000421e00dc00033d3139f80003cc1201e40000fbfecce00003d6dc9cbc00021d88411800004bd6f804000053828ac00002b9d645dc000225b254f80002063326e4000005ed7fe000007a82fbbc000058cfbe1800011d58b10400038f9455c00002d76bf6dc0001e01527f8000208de07e400031fe202e00003025e7ebc00034df33718000037739e04000399af20c000035884e3dc0003e4a982f80000de6d00e400006f76a9e0000349cc41bc00024de7081800029a775f0400003c433fc00002ea07e8dc00039113b1f800020b47f9e40001dc2784e00002a47254bc0003b60659180002579ed0040002ec7002c00002ac1c0ddc00036d5cccf80003dbf96ee4000074f6e7e000030f8fd3bc000369bbd61800016d97d904000397286dc00003a1d4cedc00003d581ff8000273498fe400017d283ae00001694b16bc000066645f180003852cb6040003600958c000006a2e9bdc0003cf258af800021e09b8e400015fc601e00003d42e89bc0000ff1c101800039683b7040003b0c7f7c0000296e8a0dc0001f89699f8000279c121e400015a5b6ce00000e606bcbc00027950611800038009d8040001a9deeac00003095625dc0000a87cf4f80002b697c6e4000040a0dfe0000395041bbc0001e0d29e180000d5a6d1040001729775c00001da0596dc0001423007f80000172ca7e400020e1462e00003f1f85ebc0001c781d7180002ec7f7e040001b52400c00003c29583dc00007602a2f80002283f60e400011fad89e00002ceeb21bc00017406a8180003a9347f04000312ff1fc00000fb3908dc0002ab3211f80003d42219e40000bfd364e000012412f4bc00015379f91800003f8730040000da70a2c00001d583eddc00025d79acf800037b44cee40000a091c7e00000e60b73bc00023c91b6180002fa68b90400000f560dc00000cd3faedc00032c097ff8000184d6afe40001f38c9ae000028aa636bc000079567f180003384316040001f032f8c000024e903bdc000297b92af80002a8e258e40003f835a1e00002556a29bc00016308b0180002aa2a97040000337d57c00003106c80dc00021713b9f80000c0f381e400039e604ce0000246ca1cbc000332b7c11800018af878040003ec780ac0000220b1c5dc00025ad8d4f800010693a6e40001a6daffe000009c9e7bbc00007f6a3e180001edc0310400035485d5c00001769d76dc0000032fa7f80003961d87e40001aff582e000016bebfebc0000c147b71800006c621e040003beb1a0c000020b4f63dc000078a102f8000163e880e40001a18729e000008b84c1bc00006b56881800037764df0400013dd1bfc00000fa4868dc0002578131f80002268079e40000853004e000020cf8d4bc00007672d9180001df80500400003ce582c0000321cc8ddc000051044cf800008f67eee40001cdb667e00001a67753bc0002df33561800000e6a59040002f4fdedc00003a8c44edc000360079ff8000214920fe400023239bae00003d70496bc0002ab7cdf1800023bbe36040003f437d8c00001b19c1bdc0000151c0af80001174138e40000105e81e000018ef409bc0001500190180003f16337040001fa1977c000031c4520dc00015f8319f800022522a1e400008000ece000013ffe3cbc0001f178e118000104a9580400001a9e6ac00003b0cda5dc0002733574f80002dc7846e400036b675fe00000aa2f9bbc000064d71e1800000ca851040002ef7af5c00002b0b516dc00032f9687f80000b98f27e4000366f7e2e00001af99debc0002489d571800029363fe0400039e2480c00001f0e903dc0001ab5122f80000355be0e4000341e109e00003b7e2a1bc0000996b281800038f8bff040003359e9fc000018c4688dc0002398791f80000411a99e4000245a1e4e0000251f574bc0001b9cc7918000196a2b0040000405c22c0000025da6ddc0002e4e42cf8000394ea4ee400022c8f47e000003d8bf3bc0000386236180001a9b939040000322d8dc000002b662edc0001fe40fff8000243892fe40000ff8f1ae00003148db6bc0002ec52ff18000354a096040001268e78c00002d944bbdc0002d92faaf80003be9bd8e400037e5e21e00002b2f1a9bc0001ff163018000213e9170400024fbfd7c00002010a00dc00021e0d39f800004cc601e4000265aacce000006f609cbc0000cfe441180003070af8040002f0968ac000034b6245dc0000b12654f80003085726e4000139517fe00001e25efbbc00018463be18000026c4b1040003091055c000004f5ff6dc0001476127f800030e3a07e40001a25e02e0000056aa7ebc0000086737180000442f9e040001883b20c000013ae0e3dc0003508d82f80000a24100e4000020c2a9e00001ad8841bc000081eb0818000151735f040000130f3fc00003ca2be8dc0001699fb1f8000094dbf9e400008de384e000003d0e54bc0001637a5918000359b2d004000356bc02c0000312e80ddc00010b70ccf8000096f56ee4000141aae7e000038583d3bc0002f6b7d6180001f71bd904000154746dc000029b08cedc0002cf641ff80000febd8fe40001fecc3ae00002b98f16bc000027785f1800001870b60400002ae558c00003890a9bdc00035a918af80000ce25b8e40002657201e0000339e289bc0002775810180002924fb7040001a123f7c00001dd3ca0dc00000d0299f800035fed21e40001c4d76ce000003502bcbc0003b27c611800011f2dd80400039e32eac00002981225dc00033fe0f4f80002385bc6e40000b8b4dfe0000066b01bbc0003cd3e9e180002af22d1040002836375c00003665996dc000149bc07f80003da30a7e40000a4d062e00000f40c5ebc00039dc5d718000046ab7e040000000000c0000⟩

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
                          (tape_leaf tape sound 31 584 4096 19 (by decide) (by decide +kernel))
                          (branch (a := 2632) (p := 4096)
                            (branch (a := 2632) (p := 8192)
                              (tape_leaf tape sound 31 2632 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 31 10824 16384 24 (by decide) (by decide +kernel)))
                            (tape_leaf tape sound 31 6728 8192 21 (by decide) (by decide +kernel))))
                        (tape_leaf tape sound 31 1608 2048 18 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 31 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 31 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 31 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (branch (a := 104) (p := 1024)
                        (branch (a := 104) (p := 2048)
                          (branch (a := 104) (p := 4096)
                            (tape_leaf tape sound 31 104 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4200) (p := 8192)
                              (branch (a := 4200) (p := 16384)
                                (branch (a := 4200) (p := 32768)
                                  (tape_leaf tape sound 31 4200 65536 29 (by decide) (by decide +kernel))
                                  (tape_leaf tape sound 31 36968 65536 31 (by decide) (by decide +kernel)))
                                (tape_leaf tape sound 31 20584 32768 25 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 31 12392 16384 23 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 31 2152 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 1128) (p := 2048)
                          (tape_leaf tape sound 31 1128 4096 19 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 31 3176 4096 20 (by decide) (by decide +kernel))))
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
    ∃ d, d≤31 ∧ gstep (tr (row n 196608)) (cut n+d)=false :=
  finish (q := 196608) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(31+1) = (196608 : Nat) % 2^(31+1)) :
    ∃ d, d≤31 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue16x17
