module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue13
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8192, 28, 512, 0x2913e6808000070e8ecd64f816c994dadc702d21b733c86832dc5e9e5c40025dfea1d2b807c2867a4f300fa65af0932813647cb69b001f50cacf6df829871b8c91703126d7cc436831014ddec1400fa05da2e7b82b2b08cabc300d1e367e28281fb90ae718002dc387b88cf81e95c96884703db1439c906837ae003824400ec107387ab83f37bdadd73028cff1a19b282d966c5b6300314e6a0d15f8231c9a47797031f74a005b682183c69ca9400e64f3694fb808fd360b84301237873c7028128822b140001171eddba4f8380762be9c702699ce2a086816ef52119c4012bd89cd12b804f48e960f3006fb95d2d32803254a52db002a9cde1dadf816c67f57d1701251a58d03682dc78d2501401e1597ff27b816c2b69c7c303b55175ee8283e12fa3dd8001c85213c4cf83aca10b9c47030a51d5dd06831c9cba564402be151813ab80a5c3bdb9730232e7017db2831cf2a9ca30002078cacd5f8295d29aeb9701184cfc21b681f0fd7b86940051320de8fb82a2b2fd64430163de543b0280579e0dd00002ca3ffb8e4f82f42ab615c7006aab13d48682ca074afdc401a06561252b82f394101cf3009cd6ca51328251708ef1b002d5cfd8cedf81d60a5bb1170299bded5c368036ded3641401949d81867b809ea56983c303dac8abca8282a8a9c1498002da4511b0cf8172bcd0904700518e08f106800a18057a440289a1129fab80a05526c573022efe0441b28070cbc0de30012de37b395f80d3945fbf970014d60f6db6801ac7fe7294036549d8ccfb83610a89804303934eedcf0283b512484c0000be007a624f83df948d71c70195c06ae88680350a82a1c40020d3d3c92b8125bd4ad8f302f0cf8975328146c56035b002e645eb82df830b3f8ca51703877d2c2836820d2df7f81400dd5e7bda7b8112aab0cfc3018d4e186682838b1047458002d657127ccf822a1466e44703f48c10e506804bef252e440361e06b8bab828e1cdb4173006c2a0425b282ab5169623000d812dde55f82350b61c3970015900029b680f3dc40de940375790b30fb838523be1c430338570a130283c05afc680002d311e0b64f829286940dc700750aa91c8683ded79745c401e772d77d2b8348ba3284f3005c0764a932803887c7c9b0009e433ed6df817ab60969170093df0de43683c7bb724c1401575d000e7b802870910bc3008e872e8282822aecb81180037a5bc2a8cf838f7b90684703d3d58aa90682101e1a224402e9e126e7ab8222b1c17d7300e8bef7f9b2836e94d55630034b1f38f15f810f4595d79701ba119ea5b6800eac37aa94006b2b80b4fb83168130584302576fe1270280e524927400010aab891a4f802323c409c70227fe0000868049a94639c40087f155312b81fde6ebc0f303b80296cd32828d4ffc8db002a609abfadf82f03913dd1700fe19a6f03683cf114e301401534c1d927b80427bfd27c301155d53ce8280f1f6b97d8001de035564cf83fa087ffc4703dcb28a7d0681092923764400573fc6f3ab82d04f72997302cbddab1db280c35a12ea30024c96bf6d5f8031a17d4b9700e06e5001b681bb95b3e69401b4987608fb8388c7dcc44303157f819b02827c5c5cf00002de48972e4f838cf6fd35c700084db7348682ca4b945dc4032f8b09452b80694e29fcf30170de10f1328338e08951b00227bb5eaedf81360f04511702edcc337c3683513959c414014b6a1fa67b831c642463c30381c975ea8282757b76e98002587dc450cf82b8c095b0470288736cd10681cded239a4403fb91497fab80532315657300d28dba61b281236dadfe3001d34e43d95f837c21f71f9701a8bc234db681c7674e529403f8e6752cfb823d66a6a04303f6b4386f0283ddfcb7ac000274f135424f80d39b2c51c702c988ef488680d57e8341c40370b484692b831beb7bf8f302d91f2f55328340d433d5b000d4841422df80b31f07051700fa7294c83680aa9f13d81400244c89fa7b80021ce82fc300dbf4e84682804177cae58003197657dccf825043af04470140f250c50682ee819a8e44036d78d32bab827595a0217300cbd1f9c5b28158eb8fc23000fccf16455f80e0a0f7a397011eff3649b6833fbc03be940359f86850fb82ab82eebc43019f57d8330282128d3188000166c847564f82d9b2912dc7026a0af3bc86822e165765c403b4bf849d2b80b2af5024f3025d5ec2893280500213e9b002cb7a0476df82a7ff5b49170208b83e4436816ed5f26c14030db5e5ae7b807850672bc303664b7f6282815334cef18003748c3f08cf833b9d2f08470132eb814906813ac44a02440326babe07ab8197ce305d73030ac53b99b283c5874b363003b926fd515f82d83578f7970141dd1185b681a3aaf54a9402f7a54814fb8117d9b43843035fa0fe4702835eb1829400038ae64b3a4f81c72f1169c703a2442f208680b2389e99c400894e60512b83d21a5ce0f3022f416fad32805c06c6adb002aa5ba75adf838a3f22fd1700ce9ce85036810df8b5d01402032623727b803d339d47c300f7a7166e82815fa3445d800291e11044cf81e145ce1c4703bba0a25d0681cc61f7d64403d408c293ab81b22962397300ad84bdfdb2810374564a3003ccc9314d5f80fa8ef16b9700f42993a1b682f6af240694009c79ca68fb808c526fe44300c34ddbbb0282781bcc500003ebeab30e4f8024f4aa95c7029315735486809ed1787dc4009f87bea52b8082c0689cf30334e7c9d132830271a471b003e4b9b74edf81ecddec311701050bd5dc36824267ece4140213fb87067b836723f403c300a727a34a82837976fec980034ea9f630cf80fc2799104701d1cd4c710680c3a7f6fa440107836e1fab82511a82457301e0bf59c1b280720c455e3002434ea6b95f80fb13bc3f9700a1db08edb683571472f29400b63c294cfb80c12e970043015159874f02827c2de1cc00001c525ae24f8214b032f1c70084ba736886817a1c2421c403e07669492b83fb9db458f303286ab9f5328166c3c0b5b0009728bf02df81f3439b251702fa7f3ca8368164e6d77814036d629a5a7b80efe3bf4fc301fdc702e6828071ca72c5800158e8d7fccf8181ee9b6447014ebd44650682833cbfae44013ad55d0bab82a58bacc17300e38deba5b281c8355ee23000fb5d64655f83d8e3f4439702535aeba9b6812a176b5e9402c17871b0fb81c4c56a9c43017333c3930282adceb6e800039a6e1c364f808a5a588dc70158c0269c86839144c9c5c40327f1ddfd2b82be480e04f3010057fc293280e4fdee49b002563d8b56df80dc0b96e9170390bf95643683043d9ccc14030078f18e7b8256ad1f8bc3005777a10282821d505f9180021856bb28cf81ac3ae5e8470396bac02906819a21d6a24402a079c567ab801b14c0fd73003e8d9c79b282ace420d630037a6631715f8361ca4c579700bed2af25b68243063a2a9403510bf534fb8040595fd8430228ed4aa70281e82717f40001468c2d9a4f8114569b89c7037cb865808682c0431fb9c401f28440b12b82e05ab840f30015b5b84d3281f48f3c0db003e8270d7adf8018aec05d17037764f4703683580fc4b01403316e0c127b83186491a7c302f8f8934e8283419e69fd80000ef8c5e4cf8104eaf57c4700ce6a5dfd0680cea3fcf6440106155973ab83b747781973024dad099db2817096406a3000cec336ed5f80731789cb9702f54eb781b680c466c2669402e2ce8888fb8173b015444301845c6a1b02819d9bf1700000eef61aae4f832f1846b5c702f200f9b48682b99b60ddc402420709c52b8377afe77cf30234ebac7132820466e1d1b00089bc452edf8187f9c9d11700770ae8fc3681d834a0441401e553d9267b818f9d69e3c3029eaa3e6a8281e83a6c6980006d853ed0cf839c41243047011f2ccd5106820e0cd11a4400b3ea15ffab80dd5aabe57300f49c06e1b2833f5ced7e30032e96ec595f81257d269f97033015a0cdb681132364d294022f6d8eacfb8264a7d92043025dd14bef02827e9b2b2c0003dbb7f5c24f836fe9a1d1c700dab7f3c8868123510dc1c402ba287ae92b81a157d878f301cd9d9bd532832d5ccd55b00016e391a2df82957a8685170348c365483681716c8f5814011efb597a7b81dc8f3eafc300698991c68280b6b538658001b9f2fd5ccf8004556f8447025542d145068041eb440e440203e82eabab8398d8a7a17301a3852545b282f2903d4230024704a5c55f835c05c4239700a7421fc9b6830937293e940386f182d0fb837bfd913c4302c6d680b3028000000008000⟩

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
                    (tape_leaf tape sound 20 72 512 13 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (tape_leaf tape sound 20 328 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 20 840 1024 16 (by decide) (by decide +kernel))))
                  (tape_leaf tape sound 20 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 20 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (tape_leaf tape sound 20 104 512 13 (by decide) (by decide +kernel))
                    (branch (a := 360) (p := 512)
                      (branch (a := 360) (p := 1024)
                        (tape_leaf tape sound 20 360 2048 17 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 20 1384 2048 20 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 20 872 1024 15 (by decide) (by decide +kernel))))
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
    ∃ d, d≤20 ∧ gstep (tr (row n 8192)) (cut n+d)=false :=
  finish (q := 8192) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(20+1) = (8192 : Nat) % 2^(20+1)) :
    ∃ d, d≤20 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue13
