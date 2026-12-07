module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue13x17
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨139264, 28, 512, 0x25841888000234c740564f83d172782dc7012bb31ebc8680ae7b5a65c40042203d9d2b82efc5db24f300ba33938932837abf46e9b0022b291f76df82534474491703fc479f443681e751a96c1402485ec8ae7b80e75e9e2bc302dd80d2628282c38699f18001feed6008cf8009bc380847032302f4490680165175024400f2363307ab80361fcb5d7303d1d03699b2801343fa363000c388d8515f80129891f7970047c4e085b6833a52d24a9403dd2e6314fb80da4ff338430047b0ab470282171d299400001d45983a4f815b898e69c701f6bfb4208680b522f999c402cd0e85512b823dfcefe0f302fd1920ad328375f38fadb002ff9efe5adf8374030dfd1701574cc1503681b89ff4d01402893854727b801569ba47c3031b1ccf6e82802b794b5d80037bfc8f44cf81b600451c4700b7a5b35d06801a502cd64401d1e91f93ab81c04255397300296ea8fdb282c9186d4a3002bf20c64d5f8249853a6b97024e90c8a1b682d745c10694005889dd68fb83836458e44302186a6abb028095e869500002cfc5500e4f8121f24595c7008820fe5486839d5ff57dc4004e5603a52b83ba103d9cf301d9c3a0d13280dfcc7b71b0021a45f44edf8363851731170187fff4dc36828e155fe41403408f50067b83ea263f03c30160fa884a8282593e13c9800267fd8930cf80472d621047034fd9eb7106830674fdfa4403cb01bf1fab81272ef5457300d81ac2c1b2814a0c265e300368b6cbb95f81bff7473f970348c5abedb6826b6ae5f29402aa0cb04cfb81b87706004300679b624f0282ebf926cc0000aa1b05e24f809e8baff1c703dfdf0e6886808fe97f21c4011220a0492b83e1fc6b58f3038db63cf53281f29cf7b5b002bc01e802df8141bd7825170238c135a83680ba88f27814033af6975a7b82b18aa44fc30019ad6fe68282ac3d4fc58003f8d96afccf80798eb86447006dae99650682a1398cae440091009e0bab81514f2bc173003bbdb2a5b2821a8d4de2300133c0b9655f830d3ac3439702e9fc52a9b6811eb9f25e9403da3decb0fb82cf08a79c43015530d6930283dbb46de80001de6743364f82bd4aad8dc7034bfc819c8682c916acc5c4002fc4e4fd2b801f97eb04f302efdd9d293281c3211949b002fa34ce56df81b13637e917036c8f986436822b7aa7cc140149a9a28e7b81a7aa8e8bc3027bd2d8028283f7c930918000777a2a28cf8095827ce84703c3ca8b29068377da03a24401776fa067ab80215643fd730283e7b179b2809f18c7d63002759768715f8255e72757970305548c25b683d4e9352a94039a659034fb81a17ca0d843010f59b5a702809c05f8f400037291549a4f836cd2f689c701477d32808683d48918b9c400338551b12b835f0c2d40f300e017974d3281632e2b0db003e3baf47adf803570ff5d1700458091703681f92fbfb0140063ac45127b82bfd880a7c30172d7704e82823328ccfd80017cb368e4cf81e909587c4702ac59d8fd0680c584f3f6440015194a73ab83a7febf197302aa70309db281ad87776a3001fd8c77ed5f83161ae0cb9700949ee281b681e548b56694000739f988fb818415864443010822ab1b0282027cfc7000032d79dbae4f80e3f73bb5c702873e9ab48682b35d39ddc40002d2f6c52b80f8ef027cf301a203bd7132822ded8ad1b003deb0642edf81c6c114d117025e0725fc3683a83bd74414028f2164267b830689d2e3c3028130416a82838bf13769800252ba35d0cf8250b2073047003046205106824e2da41a440017b916ffab8035d954e573011db30fe1b282b20a567e3002535cbf595f829b31e59f9703b78c05cdb681ba9493d29402ba9f01acfb81e14cf220430317db64ef02803bdb0e2c00007f4f52c24f8325d7e6d1c7009e9622c88681580f8ec1c403a913f5e92b835b68d378f302a5527ed532825dfaae55b000005512a2df820eeaf3851703fb767048368018791e581403b62c1c7a7b80686cb7afc303a3b61ac68283c99609658003fcde3a5ccf82f07950844700f44c7a450681e947f10e44008c3801abab80327454a1730182d77c45b2822d6100423002eee7f6c55f81ae2575239700a5a714c9b6809809403e94022ff37dd0fb808975a43c43008087b9b30280d834830800020945edd64f8029386aadc7003aa0a83c868194fb2ae5c40239a86d1d2b818a15d2a4f30177c578093282651b1469b002c2d331f6df81cf5ba1c917000158cbc436821370b0ec14038f68d92e7b8340a38fabc30350c194e28283aa655371800393b69288cf837eb28b884703d969aec9068067ea9a824402f4aa0c87ab8116597bdd73018b2dd919b2836aa1ceb630009bc233d15f80858a3f7797011d201f05b680e82a7cca9403c7c6c394fb828f6799b8430249c918c70281f6f45e140003ef6e6cba4f80f35226e9c701557e7fa08680a1134419c402d945ffd12b830694c460f302903adc2d328344457e2db001d7d572dadf82e920f87d1702715743d03680196db95014033babcaf27b811e101cc7c301a360a2ee8283fdac36dd80036b2186c4cf831909b29c470142003edd06829d7edf5644016928db13ab8053c2d4b97301118e1e7db280f12310ca300391c15fcd5f815c6d5beb9702804b9921b68197d888869400a8a7c8e8fb82b25674644300f5bc1b3b0282a05c6ed00002021b868e4f8174217b15c700b17ebcd48683d59f4dfdc403b17cf6252b81fda7231cf303e614855132808856aff1b000b745c1cedf82a602cab11701b337fa5c36827914ea6414030baf5c867b82bf76d883c30100e546ca828291a252498002a6fe48b0cf81280265904700c2230df106810bd5b47a4402562a959fab835a4093c5730378ddd541b281e7abb1de3001b9fb40395f808e193abf97012740da6db68209cb1772940145cd37ccfb83ddbdba804301d290eacf028300ea914c00015d6eb7624f822de1b271c700debca9e886804327c7a1c403f3cb40c92b82ac19d7d8f30167716e7532824c183d35b00199e5d282df801b85fda5170189fbc3283680392f6cf814004a03a4da7b83addc79cfc3033e5107668280915d10458002cfe3417ccf82f9661be44702c67f2be5068171d2c42e44034949828bab832ac27e417300493f5f25b281f69484623002fc099ae55f81eced44c39700e943a329b682996e0fde9400a7b1fc30fb82c202251c43030a839113028136bd3d6800009d9039b64f8110c7930dc702a3a5d81c86835f24c045c4025a8dbc7d2b82cb429984f3020868cfa93280f7d24ec9b000041181d6df8151c2fe691701a7c652e436806a7c4f4c1403c7e9150e7b8395c8e20bc3001bafdd828282fe4c35118003ef8ac1a8cf81a70aaf6847017e839fa90681dbb32d224401f432d5e7ab8364f9407d73035e8cb4f9b282c5692056300397819ff15f83084d6cd7970242adcfa5b6805b80b6aa940022beabb4fb83fb4c0d58430335fa9c2702830740d3740002e9be5a1a4f83f7fa3309c701225ce9008682b57bcf39c402e80886312b8381a174c0f30384d3cbcd328116af098db0030a9cacfadf83280ceadd1703794c19f03681531bbf301401a3b0ae927b8372483e27c3035f58b6ce82833e6f167d8001c2af2e64cf81dfe6b8fc47039faf8d7d0683b5e9aa764402063297f3ab8295bb9f9973006504d41db2829a224bea30034bded46d5f81bf5fde4b970161a39b01b6820ca81ae69402b1261508fb80ab6709c4430229750a9b028164d1b3f00003a73b5c2e4f819f6b2235c703987cc234868385d2e35dc4019043e4452b83c86246fcf3007b0a53f132801a545851b0002d3231aedf808468ab511700b9d4f87c3683e7d648c4140185dd08a67b82fcc4e163c300dc9d94ea828388de1be980035f92ed50cf83b8f910b0470363e04bd10681d6661c9a44009f39e07fab82a2a3b0657300e747e561b282c66ea8fe3002a2459ad95f80f5fe0e1f9700a658484db6834b86db5294021d5e702cfb831df18ba043038f49a96f028089cba8ac0003be7b78424f820b0dd951c700f730f04886812ce1da41c403c00541692b807b1ad2f8f30337583c5532813a0602d5b000849b9d22df82fa2004051700192503c836823e44b4d814012db20afa7b80ead1172fc3031d7bfd4682836c76dde5800258bb2adccf83db55f6044700ffdf95c50683f903f58e44012e7b122bab80fbc4a5217301b4bac2c5b28020827cc230029cd58f455f829522b8a39701a3a9cf49b682059304be94034b65e550fb80d1d615bc430298c0bb33028000000088000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 19 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 19 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 19 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (tape_leaf tape sound 19 72 512 13 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (tape_leaf tape sound 19 328 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 19 840 1024 16 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 19 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 19 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (tape_leaf tape sound 19 104 512 13 (by decide) (by decide +kernel))
                    (branch (a := 360) (p := 512)
                      (branch (a := 360) (p := 1024)
                        (tape_leaf tape sound 19 360 2048 19 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 19 1384 2048 17 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 19 872 1024 15 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 19 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 19 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 19 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 19 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 19 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 19 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 19 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 19 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤19 ∧ gstep (tr (row n 139264)) (cut n+d)=false :=
  finish (q := 139264) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (139264 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue13x17
