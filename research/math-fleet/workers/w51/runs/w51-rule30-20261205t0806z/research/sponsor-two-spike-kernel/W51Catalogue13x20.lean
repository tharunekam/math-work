module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue13x20
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1056768, 28, 512, 0x24e52a40800023ab4a0d64f82e99599adc700aa42f73c8680557bb5e5c401e529761d2b837477bba4f30018aaa309328151f68769b000911ea8f6df820a7904c917035f89f8c43682335971ec1400a2d98e2e7b81b38ff8abc303bd4043e28282ac034271800337d64788cf830def5a884702bece6dc9068332e91f8244036e46d787ab8119e356dd730125f75e19b2809ccbf9b63003206324d15f81f9a988779700e26ac405b683732f45ca94028b051a94fb833392bcb84303ce54b7c70283b909ff140001ed0731ba4f83d6cfe7e9c7033e392ea08682ab57ad19c4015e2478d12b831222e560f3004e50312d3282b0d5f12db003ad7715dadf838c39097d17012671c4d036801a1a96501402f62b23f27b83cc7cedc7c30173c0e9ee8281c30487dd8000cf6217c4cf81abd26f9c4703668cb1dd06825f06c6564402c6d15c13ab80d66109b973038ab8cd7db2836dec85ca300306a59ecd5f82a315feeb9702855d8821b68196004f869400f61f09e8fb827298316443035674503b02810b9311d00003a683278e4f82a47c6215c7023a493fd4868370826efdc4024a112d252b81705bbc1cf3001ba1665132816df03af1b0027df04ccedf82c7a8ffb117014ddba15c36803d17d7641400d523cd867b8217013583c303c13b2fca8283df89cd49800105acddb0cf81af8ae4904702bcb59cf10680d8df717a44029ee2969fab829d73c2c57302eb130841b2833fd484de3000acfa27395f8290f49bbf9700070fcb6db682d7e6e2729402f7f204ccfb82d34df580430311e699cf0280e4f1444c0001027b16624f80dc1f1971c702e8efb6e886828e11b6a1c4019b3be7c92b833ea40ed8f300b8a705753282683c8c35b001dd0d3f82df819e9a10a5170389c488283681d48c13f8140285775fda7b80798a64cfc3022009646682839a5a5b458001a22c567ccf804eb9f2e44703001044e506801288c12e44020df99f8bab82b6c7af417300698dd825b280cf51156230008510d1e55f80de6ab5c39702bf569429b680373414de94016093a730fb814398621c43016c80061302823ed8f868000357a40cb64f825665100dc7039804051c86836ff7fb45c402257ba37d2b8364eabe84f3026bb040a93283c6a233c9b001dce5d2d6df810a59fd6917018b4671e43680c21ee64c1401ea5c340e7b8107fedd0bc30217f7da828281dd4eac118001f314eea8cf834810a4684701853216a9068006498e2244001a0022e7ab8198bd0d7d73006b4fabf9b283a5ed115630026d5a24f15f81e889e1d79703bc6bb2a5b68197101baa9403693b14b4fb82571944584302d93d9d27028085046e74000068e7651a4f83e4963809c70200cd54008680f1a23239c4017cc381312b837b5cd7c0f301b183facd32821f81e88db003e1595ffadf80d6eb6fdd170162481af036837de622301403d52149927b83a5115927c301950c27ce8283e9946d7d800174ad2164cf8213f2f3fc47018d53767d068058953776440012b542f3ab8109fc769973039e63ef1db28298b7eeea3003fc563b6d5f812cf9f94b97037b28ec01b682db3f47e694008323fa08fb8087aa60c443008d81fd9b02834999f0f000009474932e4f8044fa8935c7015f1a0b348681ba70d85dc400a6d35d452b83094fedfcf30257de8cf13280946b5d51b001b67902aedf82658a385117027a17177c3681d57915c414007eb4e3a67b804965e063c3022d1029ea8283d342fae98000fd1ee050cf81f17f61b047035ec658d1068111c5779a44022722a57fab823b07a9657301a3ead661b2827c8f29fe300136473fd95f8142c8e31f97037cad1f4db6822087ca529403aa49a12cfb82a3048aa043004c606c6f0281553293ac0001041169424f83859f6851c70052f16b488683478c5741c4023a8100692b81af7acff8f300aa2153553282a9b6afd5b0016376d822df80c38d6b0517009f5bf8c83681deb47fd81401ef123dfa7b82dc22842fc303ff666c468281fb099ee58000f91df3dccf8308fb63044700fa0c9cc506801642ee8e4402a8e8bf2bab800bae3c217302173a25c5b280c2a69bc2300023157a455f825044bba39700bf7f3a49b683900587be9401cf855c50fb83f18e0abc43022254a4330282065455880001e7ec33564f81bed0ad2dc70154d547bc868222fe9b65c403ad50089d2b8064d87c24f30098d706893282cbf817e9b0012bcae876df824385df4917019092124436813bdb966c1402310199ae7b81fea2bb2bc302e1996b628283e0e872f1800197f4f308cf81e11fbb084700d523d5490682d31526024403db9bba07ab82abaa2c5d730036042799b28146a9bf3630002cf431515f806e27acf79700abd54585b68367fff94a9403385a3c14fb81fc4a183843039550aa470283c096e6940001706e773a4f81706d2d69c7023ccf33208680316dea99c403fdd814512b803ba090e0f3008a71fbad3281ea707aadb001c22d035adf80d33a8efd17033f7cb4503680dc46b9d01400d9b1e7727b8134370147c30154c30a6e82819dc7f05d80038a76d444cf8112ca5a1c47028fa02e5d068141f383d64403d432e693ab8104bc763973032d4871fdb281014a224a30036d1fed4d5f815065156b97020c86efa1b6829eb8700694036704d668fb8108f91be4430140327fbb0283357b185000008cf8bf0e4f805cd99695c70169ffa75486816010147dc4035eb632a52b83d88cac9cf302cbaa1dd13280cd6fd871b00217bb2b4edf836c3cc8311702c84f51dc3681c40390e4140140a1d3067b8242ce6803c302b9171f4a82825296aac98000203c5a30cf821b90dd1047023b675871068196a5eafa440053dcfa1fab8148115e457302a8a48dc1b283d8ab495e300134ba02b95f8395eaa03f9702202f3cedb6823ca2bef29400eff47d4cfb82ec3e0b004301f924a34f0281b89a1dcc00016c260ee24f80f0fae6f1c700bb1337688683ac7d9821c403f83cfd492b838c44b858f303a450d5f53282772474b5b0019bb00302df80a55b9f2517036e0f68a83683cd9e737814005c4dbe5a7b83b9f3934fc301c5070ee68280edfad6c580018acadbfccf8158f9ff6447037949e065068002f3abae4400d908c10bab837f2fc0c173001ff88fa5b28140b7bae2300134f970655f83034a504397038a89dfa9b681b7cb0f5e9401280705b0fb823b58569c43036e58b793028365e002e8000266a2a0364f81285c1c8dc700a5fa1a9c8681cbaa5dc5c401e951b1fd2b83e27eea04f301f4aac8293280efdf0a49b003e4265f56df8148d1aae91702fb9d316436822ea928cc1400e8a7358e7b83f65f338bc30316030d028283ebb6fb9180026a0adf28cf82b3c721e8470291aa14290683aaadcaa24400bd7f2167ab83107374fd7303d6c82079b280e3d98cd63001c03d9d715f82cff650579702da0ff325b68215f21e2a9403f8325934fb80fcc9e3d843019afbdea702811a6ccbf40003d2af099a4f826ebc9789c701a90ee9808683769f93b9c40360ad9cb12b8087a70c40f3010ea9044d32831307c00db00061d1f17adf81883fdc5d1701fe85907036829b4170b01401064520127b83353d35a7c300b17dc74e828031adfdfd80002a3869e4cf81ebd8097c47018d8aa1fd06811ec9a8f64400ab772d73ab8035e1bc197300d4559d9db282659a8c6a3000c36d42ed5f81ea69adcb9703c5915b81b6825039f6669402535ccc88fb81b948b9444300251b5e1b0280ecbaf57000009d652eae4f807f675ab5c7021d07cdb486808bfa5cddc40025b34dc52b80f7ff4b7cf302c77370713281ffe515d1b003313e792edf80030d0dd11702f0517cfc3682d128b4441402a203b5267b82a7789de3c30377174a6a8280eeaa586980037f83d2d0cf80d9a2c83047013e9251510681465fed1a440243fdb1ffab80ff852fe57303f8b252e1b28217cfb17e30009bc680595f81e8ffaa9f9702e5858ccdb682ac9330d29402e0d19aacfb83c9f385204302121c8fef02830fc5272c00034bd831c24f82ffcb05d1c70043e9e7c886824ec3b9c1c40004ca86e92b82d9a12c78f3036f65b7d53280f7305955b0003fd90da2df81bd75f2851701b40361483680b23bc35814022aa1757a7b83e8344aafc3003783a5c68280a0bc5465800252e1095ccf8399f1a3844700cee35d4506804f1e480e4400ad252aabab81716c53a173026f91f145b28174d4114230006356d9c55f80806750239701b8fff3c9b68336449d3e9400082866d0fb8072dcc53c430213a6ccb3028000000408000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 21 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 21 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 21 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (tape_leaf tape sound 21 72 512 13 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (tape_leaf tape sound 21 328 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 21 840 1024 16 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 21 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 21 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (tape_leaf tape sound 21 104 512 13 (by decide) (by decide +kernel))
                    (branch (a := 360) (p := 512)
                      (branch (a := 360) (p := 1024)
                        (tape_leaf tape sound 21 360 2048 17 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 21 1384 2048 21 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 21 872 1024 15 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 21 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 21 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 21 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 21 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 21 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 21 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 21 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 21 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 21 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 21 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 21 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 21 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 21 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤21 ∧ gstep (tr (row n 1056768)) (cut n+d)=false :=
  finish (q := 1056768) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(21+1) = (1056768 : Nat) % 2^(21+1)) :
    ∃ d, d≤21 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue13x20
