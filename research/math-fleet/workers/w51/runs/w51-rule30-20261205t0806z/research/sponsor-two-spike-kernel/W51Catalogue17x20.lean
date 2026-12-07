module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x20
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1179648, 28, 512, 0x35f26dc80000020642d5e4f83611f9025c70001527844868002edd50dc40226e488152b80a922b52cf302de6d0f013282d26778c1b000f880221edf823e3d0ae117032238de4c36835a14dd34140202b7adf67b831ad0c693c3017fcc811a8282f99241b98001c0fc7660cf82e08707c047009b7d6fc1068058148c0a4400a172274fab83eea3a7d57302a819fb11b2838eed5cee300071c2f2095f83b9758f0f97003cc17cddb6834cb1a7a29402279dd79cfb8309bdc0d04300dcb73bff0280e712c69c0001afb065924f8352e98d01c701209ced188683c09415b1c4001b9416b92b8189172d68f303939d45053280be2c78c5b002f73776b2df80fb4f59f5170318caf1d83682386d55081400b5f0eeaa7b8131c428bfc301ad194d968280b08b77f58003ac51624ccf82e5a00a54470379ac28b50683a2c086fe4403a263179bab81a724b9b17302c5c93d35b282f92e857230013d16fb955f8027043953970255a81ed9b680ed59f7ce9403c0e15c40fb8103983fcc4300a593b3c3028218a97cb800007ce3b6e64f8335c889bdc7029f63748c86804b1b4cb5c4026810f38d2b83bb36a5b4f300f7c88c3932830fbd8739b0037e61f006df80ce09eff917001eac7ff43680741f84dc14023da3a8fe7b82e3d9e09bc30065484a928283c7752721800156f0cf38cf82536ae0b8470170457a59068034e7e952440157e69a37ab80b9e51a2d730174e2fae9b282deecfa663002d42ac6015f81ad86b4e79703979caf95b681225b46fa940215209124fb803c2b91484301721fefd70282ec2ae92400009b5aba2a4f8174f4bf39c702283536308683d1a509a9c4002dfff3c12b8149ae91b0f3020dd6c0bd3283216652fdb003816f774adf837663b74d1702d33c5c4036832a0c12c01400c2e5f4627b8320f6f7d7c303b08a9a3e82833db83a4d8003b6778c94cf80568f92cc470330c0322d068294f06426440060eed2e3ab827606f3297302e222b20db283527e03ba3001b2c1905d5f8353b7415b97023873af31b68342c1933694001ad38d38fb83dad59dd44301e497e98b0280c078f6a00003f4e841fe4f81941cff05c7005f9411a4868297505cadc4039a0a58f52b834bb0534cf30150e4f4a1328242dc9be1b001e81a4e7edf818b1a8581170116fcb0ec3682905fc71414022a0294567b806280c973c30169e8e9ba8283cc2fbe9980006410e200cf815fc829604703ef51fa610682d1faa46a44029abf7fafab83e4ba24f5730189c0ceb1b2801fa77ace3003239ff7e95f829fcd202f9701debb75fdb6806d0347829403cde9a0fcfb825fb073704301662570df0282d04bebfc0001001300b24f801c3be721c702d1e40bb886815292bb51c403ef78c6192b8148e70dc8f303f72d7a253280dbe80b25b0001db39b12df82b929a9d5170116304cb83682502130a8140043c39e0a7b80996b1a5fc3008c2f5e36828126b8aad5800016b4b8eccf80df2faab44702e319ea95068243a8265e44035d9ff5bbab8099d4d1d17302321b5255b280d3567dd2300336e0b4b55f825a4000b3970083c054b9b68087c9ec2e940034ad7fa0fb835100efec4303ff3dc4e302804d04035800012c6853064f81f8d7461dc70354867aac868271d91195c40077d61a6d2b8334baad94f30147e202993280f5017f19b00024324fa6df805e9fded917029612d9d436823e2160fc1401b2e8cc5e7b82bfa94abbc300f63fadf282836977ea41800107909618cf8143618cd84702f04410390681673163f24400c92015d7ab823ccdac8d730379af3a89b28152928d06300074a38aa15f80741cb1c7970041825f35b6815c70551a9402d5fee084fb81e9a398a8430266b139b7028093df81c4000132576a8a4f8208f6a4d9c700bfef3c1086835ff38e89c403fd076ca12b82e99e1510f303f5023d5d32800963dc5db00388f0216adf81ce562e6d170333755f60368392e6022014023efc1c827b828064be37c302953cc59e8281c2ab61ed80018b8a6db4cf82138f5d2c4703e253670d068008e6d3864403d792ac03ab81c389b70973014c33ceedb282739b7c1a3000d3213b7d5f826bda937b97008b274d91b68280d9a0d6940217404a58fb837c66f6f44302efe846ab028029c7a2800001a928e35e4f8302907a25c701efd92e44868126bc5f0dc40387af7a152b82020cd72cf3019217390132828ab236c1b003a236081edf800d9080e1170170abb44c368277b71f341401a9f053f67b803ed02893c300ab98631a8280d150e3b98001c3e8b060cf81ec8e95c047039ab555c1068253a9fa0a4403642d9d4fab81323d65d5730121fced11b281b31196ee3002afcfcc095f815be8150f970261ca46ddb6802ce975a29403b18d1d9cfb81dc5eded043004eb1b5ff0280ba54889c00015fae53924f83962cb301c701fd0173188681af085bb1c403e28718b92b82b517eb68f302b4ca2f05328133c08ec5b002b695bcb2df80fa10bff51703e63e63d83682c38d9f081402e9fd30aa7b8283c58abfc3039ea9839682813cdc11f580017096cc4ccf82a070005447017e076ab50683f47e2cfe4400ba1c699bab81313067b17302ebd8ff35b280e602eb723001b5d27d955f82498f33539702a9c5e0d9b683b881c9ce9401e3da9a40fb81dfbcd5cc43014ac6f9c30283b146d2b800038e7084e64f83816af7bdc70093f4828c8681a724f2b5c4032bc31d8d2b81b0c2bfb4f3024de992393281824a6d39b003551fd606df83deab51f91701d6eed5f43680a0d8f2dc14015fa406fe7b83beedd29bc3008bed04928280af7c612180010c19d938cf81c9a2c2b84702ca16c459068099c33752440083f80837ab82c0c0142d7302e47918e9b282bdaab0663003625bc8015f832a82b2e79703e236a995b683e8d160fa94002dcaf324fb821cb3374843003d9b75d70280eac3d72400035c43282a4f8221bb5539c7028e5c0c308681f412d3a9c4011f0a6dc12b80d63ec3b0f302512896bd3283b004a8fdb000fb19f14adf82565ea14d170189c502403682bcd444c0140184fa5e627b81463e75d7c3023528103e8281773b3c4d80029c9cb294cf80b0e99ccc4703fd43402d06806e266a2644024bf204e3ab820a7aa529730368b0700db282a28989ba30024a89ea5d5f83f8433b5b97014c563531b683ec87b936940065a61338fb8227d143d443029c2b478b0281550f80a00000850fdffe4f821780d905c700d4848fa486828d3fdeadc403746332f52b830b33794cf303cd0586a132833f92ade1b0035fce907edf837a6a578117020d28a2ec368204fd59141402ffdc3a567b81462c5773c302bfb6d3ba82831fa24c9980037912f000cf824bf46360470134918061068313881a6a440050cfadafab814d56def5730172a610b1b282f620acce3002c00ea1e95f807dde822f97022d3ba7fdb681423d81829401d05342fcfb8019e535704303129e62df0281b00ec1fc0002ea586eb24f8321014921c7019b6159b88683d28d1551c402e2bdf0192b812e50cbc8f300fcc254253283e79f4925b001a398dd12df81c24783d5170074bd6ab836801e05e6a814028643b00a7b817e862c5fc301d4f9c4368280a33888d58002511a02eccf81e377ecb44703853d749506812582c05e4402517f5fbbab811a91dfd1730284347855b282d245c3d23000968766b55f8334017ab39700dd90aeb9b680d5f7ea2e9401fe8c21a0fb8072c379ec43014d5d6ee3028231ca0d580000759949064f8215175c1dc700a02e18ac8681354edb95c4022fc8bc6d2b82ddbda794f301d9f090993283f0049119b00145db91a6df815f1f64d91701fae373d43683513486fc1400abc04e5e7b8201291cbbc300b319abf2828285308c418000c3dd5c18cf8262b7bed84703a3c86a390682ac2b51f2440022c32fd7ab83eb549a8d73023167a489b283d63637063002e754b8a15f82e60f77c797038810fd35b6820feb3f1a940137eec684fb83a4f37aa84301cefdffb7028113f5bfc400019304f08a4f800aeb62d9c70296155e108682b84a5c89c4032e724aa12b83517dcf10f300fe544f5d3280d7f05a5db00259cc2f6adf81fcb6cc6d170351de9d603681fbfad420140096bfae827b802b83c837c301b0a05b9e8282efdc53ed8001a8ee7bb4cf82773e972c4700685ed10d0681b0f5658644002a823603ab82540c010973005d09a8edb280ccfefe1a30037576d57d5f82208b5d7b970263e9a791b681bdc902d6940357d6e858fb8071c708f443014240a0ab028000000480000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 20 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 20 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 20 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 20 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (tape_leaf tape sound 20 584 2048 20 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 20 1608 2048 19 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 20 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 20 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 20 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 20 104 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 20 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 20 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 20 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 20 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 20 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 20 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 20 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 20 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 20 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 20 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 20 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 20 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 20 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 20 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 20 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤20 ∧ gstep (tr (row n 1179648)) (cut n+d)=false :=
  finish (q := 1179648) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(20+1) = (1179648 : Nat) % 2^(20+1)) :
    ∃ d, d≤20 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x20
