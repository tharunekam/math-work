module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x13
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨12288, 28, 512, 0x3d91ac80c0002932d60224f80122dc831c70250850da88683b7e6c0e1c401a2e54b092b8251f5f798f303b206bab532809a054475b00287787142df8156c81be51702a7bab96836836b1f77381400dc1b9a1a7b82f9860d0fc30392fab126828144ee1c05800124ac3abccf839c2379a44700bc76472506834f6bb0ee4403ea5689cbab83cf1f340173000bdf1665b282692972a23002effc5ba55f83fc29b0839702a1333be9b6800f53dc9e9403ac31a370fb82fa01225c43034e6a7d53028185acdf28000217e06b764f82f138f7cdc7018af60cdc8680aae3ea85c40266c8afbd2b8263d69844f302dfa0f4e93281da004509b0039750f396df8202cdc1291700cb0a2aa436821c9a320c1402f3154ace7b823d620dcbc302480253c28281905bf4518002d0212d68cf801e905aa84700bf6d98690681bfb4d2e2440357d20427ab832087cd3d73021154ea39b282b60d7c9630033e0ea9b15f81d69d1d97970349e46165b68268988b6a9403c64b3cf4fb831e4be2184302036131e702837fc949b40000c43c76da4f8296e435c9c7034f5a2bc08681bcebd879c402893c7af12b8107f8d900f300ec8b608d3280fb629ccdb00277b33cbadf833b4f379d17003c1bb2303680bd064e70140085c278527b80a2d229e7c30144ec028e8280ae628b3d8001d06a4fa4cf805893a73c4700699799bd0680c0161ab64400926becb3ab824bf0b5597302cb39e65db281aef5122a30039bc2542d5f83ee06888b970030e25641b6831dcfa9269402d2d4e5c8fb82e89d1c044302d345015b028113e26bb0000228fdcaee4f81c12e2975c7027abf967486836f6bfa9dc40341b830852b81ac38f33cf302314891313281b7774811b000c8c99eeedf831105c611170348be9fbc3681ad54e8841401b9f046667b825b8015a3c300e99fff2a8280ec47f029800244e17690cf83b14bc1f047004fc0dd910683db5e10da440118ff8e3fab80a98c40a573020667b221b2803933eb3e30017d027c195f8172c2d5df97004e890f8db6807e613b9294008ffec8ecfb81e49211e043012b20482f0281bf0ca0ec0000370ba8024f83a9e6ac11c7039d9bbf088681694dbd01c400559202a92b80024207b8f303aba71f9532818e6f9295b0016c478be2df82f8050045170169b85f8836813d00ac1814039f431f3a7b80f8acbfefc302fe0a21068281e18458a58001f1b9451ccf802f4ff744470118562805068380e6d94e4402cbbef76bab819152c0617303d820a785b282e7a33e023000f30a83055f82087f45e397036baf3c89b68002bc57fe9403e6321010fb81b07a00fc430320ef56730282fd3ce0c80003a52bbe964f80e9a527edc70379ffe67c868372d615a5c400d377b75d2b8018961fe4f30094ce6ec93283328e8029b003013d0e36df819e9bcf09170123dbc204368344a3622c1401a3c6c06e7b81040207ebc30063a278228280c80c4eb18003b2584cc8cf813648d5c8470085b44e890681298403c2440000fa89c7ab8224fd0c1d7301f87f1659b283903048f63001896577115f8147974fb7970355cc6645b6818257cf8a940099f7e454fb83662993784301ed5073870283b6f1465400013be164fa4f812710afa9c70034f4c9e08681317ca4d9c4032514f8912b80c73ae420f3015feaceed32834c94ededb001b9d9be1adf81686cedbd170236bb349036819fd9b79014009a6861b27b828d972d87c303b0488a2e828045bf7f1d8003f4f2c884cf81d7a812dc47019428b89d06803de5db1644020d8fabd3ab8080da93f97301c7ddb3bdb2814b9d188a3003920ef00d5f80cacad3ab97011652c3e1b6809813aec69401360f2ba8fb816dd73b2443019305627b0282d2b612100003aef118ce4f81187c3bd5c701a68c47148680b72363bdc400ec963e652b82661fb75cf30221a01c11328100513531b00294f89e0edf82356f217117023e26401c3680a89a8da41400aec6fac67b83dc39a9c3c303ef22308a82819dafef098001fce6abf0cf83e874f5504703bc8a693106807616f1ba4402908a725fab81563d5485730285c67e81b28164e7c89e30013de654795f820d16beff97014f573e2db681a79ac93294033038358cfb837986944043028802f80f028165fae88c0001781ac3a24f811d0284b1c703d89fd128868205c60f61c4033c2b0c892b83769f5218f3021da88b35328202b19ff5b0001a366ec2df8208c491651702a4e8d4e83682bc53c6b814031e9fbc9a7b815228918fc30304d416a6828108d99e858003dde6583ccf816afb432447018a20a0a506801ee5176e4403d61ade4bab8281ab7481730034eda4e5b283a769d42230014055e1255f81363b78039700fb9c6369b680e2adda1e940063a6f4f0fb8135d6f3dc430031c41bd30280915760a800019b6a0cf64f83eaa4bc4dc70348222c5c868300bae905c4018e64a83d2b80ffdd09c4f301f2cd37693283e537fb89b000c85b7516df83572e17a91702a90ccd2436814520298c140298a2d84e7b82009ac84bc302bb734142828036fafad180039cd465e8cf829fce7028470397e6d3e906800ce3ab6244007537b0a7ab80391fa1bd7300a9627ab9b2826f8e3c163002b83f55315f83d37bc31797015a9391e5b6828c410fea94032eb30874fb8061c3cc9843009ba997670280548f2934000389c7395a4f81a5481b49c7011de0134086818c77faf9c403e569ee712b83a0bcd380f300d0bef70d3282cbaaaf4db00290dde73adf83b3e3af1d170288108bb0368116f2f7f014039bbe98d27b81d267a467c300f4ff7d0e828387a760bd80013cfb1224cf8371c6c8bc4700ec6c3f3d0683dbf6d836440080a11a33ab807b2d52d97300b35457ddb281242313aa3003576d2cad5f83db70610b9701ab4d3ec1b6822d334fa69400bb63de48fb80acee3684430159fc81db0282e01f6d3000002e7a866e4f8283c2c9f5c70090cd21f48683a5b2cf1dc400580551052b80c13bb8bcf301b39630b132814490ad91b002bbf6306edf839dae729117012d39db3c36832abaa4041401cf7cabe67b81c0218323c302905c07aa8282e9cbe7a9800332a4e910cf835f5e3b704702e0c129110683b7ac075a440350a6a1bfab832d8a15257302f6fa81a1b281b7242cbe3003bd63de995f83a74ed35f97019e37d30db680368fca129401f7b3be6cfb80a6e71f6043033807f4af0280a5272d6c0000d493cf824f82c6cd6291c701fedabc88868078743e81c400490a7d292b80a188d338f302d2bcfe1532824170a115b00185a71f62df8131ce98c5170390bb6f0836825fe7ff981403989800ba7b8195a6246fc303a920a38682804d820f258000413b6c9ccf805ad90ac44701406c608506829db35ace4400590e8bebab827ed9c6e1730090916a05b28218eacd823002afaac1855f80727f33639703b9e1cc09b683a935667e9402d1a67d90fb80193e047c43013cc519f302820efd72480000aaf3b8164f8087f44e6dc70390cc0bfc8681bbcb9e25c4019508eedd2b8352e6d564f300b14860493280854f8ba9b002d831b5b6df818237f389170070755b843681cc626aac1402ea4e38ee7b818888d16bc300172729a28283b4d4d131800111da2f48cf8343fd154847002c931f090681f0a653424401257d5947ab80ff03d19d73012a875ad9b283bcbd0f763002200731915f83b216ac37970259c1a4c5b68116e41e0a9403c5be1dd4fb818b0f14f84302a5deef070281e77976d40002bca9c77a4f80adc62e29c702f85bb560868334803659c4007b6361112b83d441f2a0f30063e5dd6d3280f31e9b6db0008e85f59adf80faa1e73d170178128d103680cffce110140180fcf6327b80bfcba407c30283fe12ae8280a240719d80017eaf7404cf827124485c4701a2e2c41d0680efc42b964403681f0e53ab83a6cba3797300efa03e3db2832124740a30011c43ae8d5f809390212b970232ca5d61b6802c28fa469401cd826f28fb80d3735ea443022efde6fb0282d101da900001c7fd5b4e4f8111cfb455c7027030de948682f1e2ee3dc40184093ee52b82120a54dcf30076f66a913281b9afc4b1b003ccc8ce8edf8139213df117020733d99c368353016b241403bcbbf7467b8323bbfb43c30195de590a82808374bf8980013e329b70cf82f84053d0470151f6dab10682707e5f3a4401bafc7fdfab808e47cd0573022caaf801b283682f941e3000f2518cf95f82ad03a47f9700a5568eadb68206ed08b29402a52d6d0cfb80ce963fc04302c543218f02800000000c000⟩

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
                  (tape_leaf tape sound 19 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (branch (a := 200) (p := 512)
                      (branch (a := 200) (p := 1024)
                        (tape_leaf tape sound 19 200 2048 19 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 19 1224 2048 17 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 19 712 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 19 456 512 13 (by decide) (by decide +kernel)))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 19 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 19 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (branch (a := 232) (p := 512)
                      (tape_leaf tape sound 19 232 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 19 744 1024 16 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 19 488 512 13 (by decide) (by decide +kernel))))))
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
    ∃ d, d≤19 ∧ gstep (tr (row n 12288)) (cut n+d)=false :=
  finish (q := 12288) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (12288 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x13
