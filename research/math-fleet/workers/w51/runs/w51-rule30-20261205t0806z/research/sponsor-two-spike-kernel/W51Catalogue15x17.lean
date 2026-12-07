module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue15x17
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨163840, 28, 512, 0x3f1d8d8a000014a51c7fe4f839f441105c701a8df57a48680a14316adc402784bbaf52b8129b0414cf3013fdb4ea13280d9a845e1b0000e77487edf817f495f811703ffe94aec3681a8f231141401daecb2567b80b2103f73c30239bb8bba82808d8f24998003354df800cf81167afb6047005a1818610683a7a8f26a4401f95e05afab837531f6f57301995f78b1b28032ce14ce300086c389e95f83d29fda2f970331012ffdb683a051b9829402a13f6afcfb813d4ded7043019379badf0281339579fc00008c6046b24f80fc62e121c7028e60a1b8868022bbdd51c402431f78192b83ecf753c8f301276a0c25328036ad8125b00373a8e512df82aeaa0bd517034f6972b836831fcd8ea81400945d980a7b82ffabe45fc3019c92ac368281188ed0d58001b4c57aeccf83b267e4b44703d0ff6c9506826a8a385e4400bcc4a7bbab8262bf27d17302851c4055b281205dbbd230028caa6eb55f83cf9ae2b3970072d226b9b68161e0622e9403e95489a0fb81c6f7a1ec4302dee7f6e30283ae5b75580001e47931064f819b70441dc70151f580ac8681da451395c400cda4446d2b82ade12f94f3031f2b089932830d49c919b002c511b9a6df83e74bbcd9170296b6fbd4368107b06efc14009eaaf65e7b81864974bbc30138f7c3f28280f688a44180011fdd0418cf8009cfa6d847028991823906830b0059f24400b23d17d7ab83eff8b28d73010603bc89b28007ce9f06300368da60a15f832203cfc79700e654c535b6804a9c571a94019fbf9e84fb800e2b82a843017dbd67b70280275c67c40000428e388a4f80b05f5ad9c7032ec5261086823dfba489c400c23822a12b8190bfe710f301a418675d328187ac425db003db87676adf8005e2046d1703dc2d456036821310cc201401b22b06827b821b4f0037c300eac0939e82812a9a4bed8000c681b3b4cf804d245f2c4702a12b890d06800fbb5d864400863a7e03ab814bfda90973008b8260edb282b433161a3002e7642d7d5f801832957b9702709b8f91b6808b5cfad69400f2830058fb809e48e0f44301379968ab0283c65c5c800003478aad5e4f8371a91025c702954df84486827612550dc403a00208152b83df91352cf300d7578f013281dad7f8c1b000f2bca21edf81c9788ae11700ea4c5e4c3683f5dd5d341401528d2df67b827b0e4693c3011026011a82828e09c1b980037af7f660cf808d7987c047016693efc106826e9b0c0a4403d620a74fab82a75627d573039e0f7b11b2831059dcee3001006f72095f8143820f0f97026465fcddb682929d27a29401f40a579cfb820afd40d04303dac5bbff02812b1e469c00005db4e5924f81b34b0d01c703b05e6d188682fd1b95b1c400f9d096b92b80dc36ad68f30210edc50532801548f8c5b0014c3ef6b2df8025cbd9f5170334b871d83680b1a2d5081401885c6eaa7b80a7f6a8bfc301f82fcd968280f14bf7f58000eabde24ccf836b4d8a54470315eea8b506803ab706fe4402cb9f979bab80210339b1730059f3bd35b283709505723000ce3a7b955f82b5b9b9539701c8c49ed9b683f2d477ce9401b097dc40fb81af0cbfcc4301036a33c30281ec03fcb800029e6836e64f82ac5c09bdc701cea5f48c8681046bccb5c4018f8d738d2b8001e225b4f30036a00c3932830ed70739b003cba57006df831b996ff91703b43efff43680d2fe04dc14023d4d28fe7b808098609bc3006e6eca928283f9efa72180016aaa4f38cf80033460b847030fc3fa590683e4146952440032581a37ab818d4b9a2d7301f3847ae9b28143357a66300158b446015f815f5b34e7970141872f95b682b57cc6fa9400a3c21124fb82dcbf11484300ae836fd70280116669240002264b3a2a4f81128e3f39c7038746b6308681c08989a9c403d3e573c12b8340f811b0f302ff5840bd3281b912d2fdb002e083f74adf825bcf374d17021e66dc403682c99d92c01402872f74627b818cd277d7c301c7561a3e8280a6eaba4d8003112b0c94cf80f32112cc47004474b22d06818f15e4264403508252e3ab80fe9a73297301579b320db281fed483ba3003de98105d5f809f2fc15b970105502f31b68361ce133694035cf00d38fb83bca31dd44302e27d698b0281cedc76a000009438c1fe4f81d57c7f05c702bce791a486823a30dcadc4001523d8f52b80cc23d34cf30050f674a132834be21be1b0036350ce7edf822c2105811700032830ec36836bef471414007b8314567b8299e94973c3013d1e69ba8282f63f3e99800186bc6200cf806a6ea96047037c8b7a6106823306246a440304c9ffafab804146a4f57301a9604eb1b2810685face300000b877e95f803e2aa02f9701105cf5fdb680609dc7829401305120fcfb805c09f37043027144f0df028082d66bfc0002f3fe80b24f8232fc6721c70378fa8bb88680db353b51c40009bd46192b82033a8dc8f3035848fa25328333f68b25b000efea1b12df814bce29d51703b2a3ccb8368203bdb0a8140162f61e0a7b8285359a5fc3028d5dde36828020252ad58003820138eccf82db582ab4470367e06a95068390e8a65e4402366575bbab815c1951d1730273f3d255b2806b2dfdd230008eea34b55f806b7980b3970235a2d4b9b68288c66c2e940093b4ffa0fb80075e6fec43016e2044e30280020d83580000e685d3064f8358eec61dc702ecdbfaac86805dbd9195c4005d149a6d2b81906b2d94f301f7f5829932832ee2ff19b002fc58cfa6df82481d5ed917017d2659d436814d18e0fc140332644c5e7b8399edcabbc3027b952df2828173806a4180004e9e1618cf81b7e00cd8470363e090390680d772e3f2440197be95d7ab83be472c8d7303565dba89b2827fd20d063003c6560aa15f828d9e31c7970376b6df35b68374dfd51a94017ca06084fb81bc3018a8430229feb9b70283c17a01c40003fc39ea8a4f81e1fd24d9c703265fbc108680f1ee0e89c400df8aeca12b80f74b9510f3007a26bd5d328174bc5c5db003176fa16adf80e83dae6d1701b8ccdf60368389cd82201401b2b19c827b828d593e37c303e013459e8283fed6e1ed800273b9edb4cf82d067dd2c4702c5a1e70d0682cd0853864402a48e2c03ab830992370973017a5d4eedb280d2c7fc1a30034194bb7d5f83fb54137b9701889ecd91b682cbea20d694005d48ca58fb81c24c76f443011108c6ab02829cfa228000030fe6635e4f811ebbfa25c701eb91ae44868238c1df0dc402aa8dfa152b8155bd572cf3031689b901328368c8b6c1b0025ba8881edf83c89a00e11703fe72344c3681f18b9f34140235e8d3f67b814034a893c302ba2ee31a8280ca8963b98000e9553060cf83fc2f15c04701b4cdd5c1068025377a0a44030a5f1d4fab81b1a7e5d5730348246d11b280401b16ee3002d14e4c095f83bba3950f9703d92fc6ddb68242baf5a2940018af9d9cfb8275165ed04303ff1935ff02819e15089c000076ccd3924f82e5303301c7012992f3188683f2efdbb1c4002fe998b92b825d3c6b68f30281e6af053283fdb90ec5b002dfc73cb2df8317403ff51703e141e3d83683858b1f081403f207b0aa7b80b9800abfc3031f9003968281c79b91f58002f4624c4ccf83f459805447001d64eab50682ae8facfe440115dae99bab816d96e7b17301eefa7f35b2809ef66b7230000eebfd955f83c7adb35397000f9060d9b680060149ce9402daf71a40fb83ffe155cc430139c079c302813ff752b80002f4be04e64f8108ef77bdc7028d10028c8683d52172b5c4033a0b9d8d2b835c103fb4f303417412393282a915ed39b00281c05606df805589d1f917034d1955f43680100a72dc1403675d86fe7b8093aa529bc3018ab1849282806532e121800141ad5938cf82cffd42b84703280d44590683e739b752440160148837ab83b27b942d7300a9a698e9b283382230663002bcc948015f82da8132e7970085a72995b6809d79e0fa940126f17324fb80245ab7484301bde0f5d70283980e5724000041a3a82a4f8135f3d539c702151c8c308680002453a9c401c0f4edc12b82c9de43b0f3017bbd16bd3281741328fdb001878a714adf83e34d214d17026f78824036802a82c4c01401b9e0de627b8096b0f5d7c3030d7b903e8282c7e5bc4d8003e98a3294cf82bec01ccc470074a6c02d06803736ea2644037a8884e3ab819b5e252973002464f00db282fcce09ba3000b4096a5d5f80e647bb5b97030bc4b531b681eea9393694028a489338fb80a125c3d44300e15ec78b0280000000a0000⟩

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
                      (branch (a := 72) (p := 1024)
                        (tape_leaf tape sound 20 72 2048 20 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 20 1096 2048 19 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 20 584 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 20 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 20 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 20 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 20 104 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 20 616 1024 18 (by decide) (by decide +kernel)))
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
    ∃ d, d≤20 ∧ gstep (tr (row n 163840)) (cut n+d)=false :=
  finish (q := 163840) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(20+1) = (163840 : Nat) % 2^(20+1)) :
    ∃ d, d≤20 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue15x17
