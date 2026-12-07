module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x23
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8392704, 224, 512, 0x3fa0a2004000075dacb1db002544dc02d80024aefecda3002fe92b2c00000534b6601b0035563c779800083e3772e3002f52c9ddc00037357eb85b000ab215d358001db4464b230036c789cf80001e7a9fe79b0015ca305618003c9396aa63003d557fee40002840465bdb0018254c28d80016174007a30017bff17e00000b95f6b21b0031415d8598002db71ef0e3001d11b83bc00017d513965b0019ee088158000b264ba1230026470c618000118633859b003a502aa01800087109fc63000b9bb49040003a24b721db00236bf1f2d80027530c5da3002a6237dc0000119077f01b000c2524e798000dd10662e300110309edc000198941a85b000f8dcd635800000a421b23003e3074ff800021b838379b002f198c8618000d9e0b5a630027df11fe40001f9884cbdb00278d2a18d80033a25cb7a300086732ae00000fb6f2c21b003546355598001663a620e300326b6c6bc000395033c65b0032241cd158003cc4f39123002e0aa2f1800034757f759b00303e8b70180008c3a82c630019231060400036309f51db0009824462d8001b500eeda3001375288c0000130bd6801b0021149ed798002be6bb52e300121abebdc00008a16ed85b00062a12b358002045356b230035953faf80000d7f10c79b0022fb82b618002bd30a0a63002699cc8e40000d906afbdb00259957c8d80038d0cc27a3000160a31e00002460b0121b00116c45e59800012e1d90e300076e1d9bc00005947f765b0000385f2158002a6020c123001ba24601800010e9f6a59b0000a8d7c018002f3827dc63000541487040003de4b741db001ac1b812d800173e06fda3003c37187c00001431df901b0013c62ec7980021cf53c2e3002c8c570dc00006f1e7c85b00307e7383580014b9e2bb23001b46929f80000a7d70979b001c46ede6180004be7a7a63000dbb391e40002a47936bdb002883ba78d8001e9c0d97a3000c6819ce000032dcbb621b000cc6cab5980031d2fec0e30005cabecbc0000f6a5ba65b00219c89f158002d1c78f123000d2f191180002742dbd59b001a3f9a9018003f3f8c0c6300317a208040000d04b731db000551ea82d80028cf724da300236f53ac00001bfdcbe01b000065e3f79800265bc6f2e3003550815dc00016a962385b001dc4ae53580032d54bcb23003da82c4f800013dedb679b003dbad3d61800325a5f2a63002c189f6e40000bb9b9dbdb003ba5dfa8d80023eec487a3002a1204fe0000301247321b00333d8a05980027d17470e3003791c6bbc0002d3c02165b000b1d770158003fd42c2123000264cae1800032d9b6059b0038db2a2018003cc3b17c630016edfe10400002778ea1db002b4cdb72d80029a7ffdda30030704c5c0000138e93701b001fa7ea679800194928e2e3000fb1ce6dc00008bf6e285b001a06cae3580015ef579b230014244b7f800017e2c1b79b001b5d680618001134c3da63001d16b57e40001e554f4bdb0027aeb098d8002236c037a30018ef192e00001b5091421b001e6c7fd59800007ab2a0e3002d684aebc0000aca9c465b003af2d6515800215ad11123000a0a28718000320b5ef59b002ec66bf01800304d52ac63002e9f0ae040001d4556d1db0006b182e2d8000a8aff6da3003dede30c000000b7e3001b003224b95798002afdfcd2e30001c1813dc0003b59cd585b0018fe883358001373d9eb230028969f2f800021f4d4479b000c576d3618002f89b88a63001b2fe30e40003ddb8c7bdb000bd65548d800322392a7a300105c719e0000101686921b0004712f659800079e4910e3002ad8a51bc0000c95f2f65b003f8329a158000b13544123002261c781800004fbc8259b0036207c4018001d7b5e5c63001d9292f040002985c2c1db001ef4b292d8002ce1b67da3000e32dcfc00003b92a3101b000d767a479800291fe742e3003a536f8dc00007dd53485b003cb1ef035800028bbe3b2300195f741f80002e7651179b000b5c096618003a4773fa630000be409e40003e77cfebdb0023e14ff8d80012ac4b17a30026c8874e0000306187e21b002df9d135980020061640e3002e7fcc4bc0000959a0265b0016d5be7158002c11617123002ebf4a91800022ce37559b003a8d6b1018003a5f3f8c6300123a5c0040001cd6feb1db00249db202d80038db70cda3003cb9c12c00003bcab4601b0034f7c27798002fa68972e30033d707ddc0003b1a30b85b000b8913d35800339b604b2300260bafcf80003b12c9e79b002bd33e56180000d0c4aa630026398dee40000c4fb05bdb000291c628d800281dde07a30016586b7e000011b614b21b002da3cf85980000b620f0e300202c6a3bc0000d9a71965b002f92028158001766c1a1230000b7ba6180003caa15859b000b9920a018003fa5ebfc63001837a290400027260521db002f922ff2d80000096a5da3001f7351dc000005e491f01b00372deee79800053a9c62e300325ed7edc000293ff7a85b000ade5b6358001d2cf01b2300315772ff800013633e379b002425d28618000dc4155a630003d113fe40001dd1cacbdb003f838c18d800153e8ab7a30007ec70ae00002649ecc21b001b45af5598003ae1dc20e30027baf66bc0001033c9c65b000fb31ad1580013f4559123002607e0f18000331079759b0015bd457018000d5bb22c63002518da60400013e07551db0021fb6e62d8000f4d3ceda30024e71a8c00003fb74c801b001e0aacd7980035d48d52e300236f54bdc0002c6838d85b0016eb5cb3580022fc0f6b23003cd0b5af80002bdec6c79b0010a924b618003ce4240a630036e0da8e4000207610fbdb00056eb5c8d80009403627a3003a06a91e0000109342121b003a0013e598001b542790e300238b1f9bc000187021765b000dd99d2158001a632ec12300231cf40180000852e8a59b0031d06dc01800172919dc63003d803a704000140b5541db00333d1212d800237dccfda30038c3127c000024a351901b0019018cc7980009d451c2e300364cb50dc0002509b9c85b000a79118358003313b0bb23003e5e389f80002fd522979b0003dd8be618000202487a63000dc3a31e4000204acd6bdb000fc90878d80035726b97a30039178bce00003f2641621b00335f7cb59800242818c0e3002e72eccbc0001e4071a65b00104fd7f1580015b1eaf123002944ab1180000f2651d59b002e01e89018001f45f20c63000ba9d280400019386531db002b2d7882d8000a41f04da3001cdb15ac00003c08bde01b00120491f798001cae20f2e3002f5ce75dc00008c9b0385b000d0f1c53580015cfb1cb23002d58864f80003ee121679b000a7df5d618001ec9c92a630020a1196e40003f5773dbdb0019b9f5a8d80006a0fa87a3002129e6fe00001a7441321b001531d805980008abb670e3000d8078bbc0002758f8165b0011727d01580031b3c221230039b710e180000c3bf0059b003e0f5c20180000d5ef7c63001e2a381040001bed14a1db0037a3c972d8003b24addda3000101ce5c0000184069701b0023e48c6798001c69aae2e300154dd06dc0003894ac285b002fbb50e3580031e0419b23003bfc297f80001ff417b79b00260de206180015d021da63002097a77e40000344654bdb003445a298d80000c1d237a300357e3f2e00003ab9a3421b0015d265d598002508aca0e30020a988ebc0003e327e465b002797a451580011d7cf112300180886718000069704f59b0023329df01800325b90ac630021ba94e0400019ddb4d1db0012b4e4e2d80007e8b96da3001771e10c000009acc1001b0006684357980018edfad2e3000bba1f3dc0003e027f585b003add0a3358003a568beb23003a7f0d2f800009cc8e479b001c6fbf3618000474aa8a63003c3c5d0e400003154a7bdb00291e3f48d800131baca7a3001530cb9e00002ce4b0921b000512b56598003504cf10e30022cdd31bc0002c0098f65b00254c57a1580037365e4123003bf66d8180000b319a259b002a036a4018001d90945c630013e048f04000152658c1db003dec0492d80036b8907da300057c8efc000026cdb5101b0035a3204798002f9a1d42e3002b96618dc00010e6c1485b001f3a3903580031fe643b23003eda861f8000089dd3179b000bd1876618000f119dfa63000174369e400009768debdb001b1851f8d800395c5517a3001dd3994e0000108e91e21b002083fb3598000bcd9c40e30006dffe4bc0000dcc76265b003bdc9071580008a58b712300363b2891800008051d559b0010c1f9101800133a398c6300000002004000⟩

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
                (tape_leaf tape sound 25 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 25 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 25 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 25 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 25 4552 16384 25 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 25 12744 16384 23 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 25 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 25 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 25 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 25 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 25 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 25 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 25 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 25 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 25 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 25 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 25 6120 16384 25 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 25 14312 16384 23 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 25 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 25 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 25 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 25 56 64 6 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤25 ∧ gstep (tr (row n 8392704)) (cut n+d)=false :=
  finish (q := 8392704) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(25+1) = (8392704 : Nat) % 2^(25+1)) :
    ∃ d, d≤25 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x23
