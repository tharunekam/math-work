module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue17x18
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨393216, 56, 512, 0x2158a81800003606a9725c701fdca2a0dc402e7df162cf302c756c7c1b0012f8f2fe11701518ae4341402bf779793c301860b76b980027a584ac047021a9fdf0a44037cc3e6d57303b4737fee30003ebc6c0f97036e85b2a2940229aca3d0430100db659c000200fe5001c7018718aeb1c4035f7eb868f302f2f899c5b0033cd648f51701bdbb760814006f4d65bfc3035dc6b0f580005edca9544700b7f17bfe4400b54a98b1730285511c7230033d691e539702cc5cbcce9403c341facc43031a009bb800039da504bdc7017f27d5b5c402de5ec4b4f301a9b40239b00061b48ef91700953effdc1403b20f2f9bc302966eae218001984805b84701cbbdc65244005fc7952d730314e3b7663002e4c371e79701e004d1fa9400f636d64843005431ac2400035b62e039c701174788a9c403d3c318b0f302462469fdb001ed40064d17018181b7c01401ebe6e6d7c3020230cf4d800294da31cc4700767803264402b8dd7829730150cff8ba3000c1cf645b970273992e369402615264d44300c30abfa00001355f3805c700bc5679adc4002bb2de4cf303d73ef4e1b001f597be8117006f9e6e141403da251e73c3001a1cab998000bc1cfe604702a6b0636a440239d581f5730097c75fce30015f01fb2f970202bc968294006cd860704303cc11e0fc000053013a21c700ad67ac51c403cc8722c8f302b6077025b003cfbeb2d51702e4d4e7a814015da2cf5fc3032f6895d58000bfbecbb44703c2d6f55e4400b09784d1730215ba6cd23002dbf3e7b39700becb672e94026359aaec43017859d058000128a3d71dc701b8a28e95c40279071a94f301cf549a19b002d6bfddd91702e7400bfc1400e77c4dbbc302786405418000c4389fd84703df0750f244028ed7d98d730376ceb0063003a1cc0ac79701f8842a1a9400188245a8430066f3c4c4000046e11dd9c701933dad89c403842a0010f30085e14f5db0032accef6d1703a7a72b201402d293b737c3012affd4ed80032b98e22c4702f5af3086440244c98e09730235c0b91a300055e2427b9700a2057bd6940065ded5f443026002b5800000c99e4325c700161b260dc4013545ca2cf301f2758bc1b000516e2be11700da9450341402f274d393c303148182b98002512346c047017a32430a440207c70ad5730161c983ee30035ab8100f97008bf906a294031e5e27d04302a906d19c000300c4bc01c70193f00ab1c403a25e7c68f30239027dc5b0023d10d4f517019e7792081400d72349bfc3004fc624f58001e84dc5544701960e17fe4403c01a8cb17303aaac5072300307b98a53970396fb48ce9402e0a13ecc4301b9a0cfb80001cb4638bdc7037f9a29b5c402019a70b4f301c0418e39b000ed22c2f917009c880bdc1400a81b039bc3019237aa218003921ed9b8470156b39a52440239c4b12d7301f304fb6630035a8bdde797012586adfa9403763722484301483900240003151d8439c7021517cca9c4026c5c24b0f300b1c895fdb00133162a4d1700f66a5bc01400ccc392d7c30163db4b4d8002530fbdcc4702dcc0af26440044a3f4297301dd8becba30015b82e05b9702fec332369402c6dff0d4430289efbba0000377cc2405c703f53f8dadc402f10d4a4cf3032b6cf8e1b003368c32811700ad02f21414002bff8a73c303ef00bf998000cf71ea6047032d55076a440381901df573017c831bce30015bc4df2f9700739182829401c206d47043035b1e9cfc00038e1a2621c70038ed6051c40059e76ec8f3009833e425b0012f5a5ed51701ad453ba81403aa8bd35fc301dc03b9d58000d60c97b447007340315e44035dc0e8d173013fb178d230026ee6f3b397037cd1832e94022dc246ec43005361dc5800035121b31dc700e7c46295c4003327ee94f30214671e19b00135f2e9d917003b4c2ffc1400102b79bbc3038e38c941800320d84bd84700b0116cf244022044bd8d7303df9c140630015523dec79701dce6f61a9400121b09a84302d22a48c40002d8c0a9d9c700f1897189c403b44bcc10f3022246d35db00034007b6d1701d536bf20140213a8fb37c301ba0290ed800123499e2c4700c670848644014d6d520973029347b51a3001b901ce7b9702e5e507d6940277b179f44302ec28f18000030b6fa725c7031bf0da0dc400bd0d262cf301ed6df7c1b000d3a6dfe117022277f43414013e61a793c3011040c6b98000d4e99ac04700d6146f0a4402513dd6d57303cf398fee30019b4d5c0f97029255c2a2940130d893d04300b929f59c00025ceaa001c700df10deb1c40000274868f302050209c5b0020e4a38f517020f88660814008aac95bfc302803920f58002c64ff95447000bd2abfe4403fcbb28b173033fb04c7230009514ae5397003a118cce94000282eacc4300d4b2abb80003acbcd4bdc7007c8ea5b5c4036cc8f4b4f302fd5c7239b002e809def91701e5c16fdc140056d89f9bc30079311e2180004e62f5b84703626c565244036862a52d730392f2676630018b4c81e79701a38281fa9403a2066648430187621c24000371111039c7038c49b8a9c401f91548b0f3015d7eb9fdb0026ed2364d170309c1a7c01403ae3af6d7c3007a10df4d8000666ce1cc4701cf98f3264401d41c08297300e4cc48ba3000a64c345b970057e67e36940030acb4d44303e1794fa00001670c4805c7008f8f69adc400b3494e4cf300873504e1b002eb684e8117011aae7e1414010bf48e73c302d85a1b998001890eae604702da86936a44022cf771f57302e7410fce3001a1cd4b2f9702be6306829403a73490704303e340f0fc0001ecfc0a21c70012ee7c51c400b7c6d2c8f3017f6e2025b001c443a2d51702d47a57a81402db875f5fc302d2b3e5d58001a107bbb447036079e55e4402bebf94d17301123b5cd23001dcfff7b39701315e172e9401262adaec4303135f60580001023ca71dc700239c3e95c400ef662a94f30000ca2a19b000f32ecdd917038ea63bfc14014820fdbbc30189a4154180001f03afd84702e33860f244025344498d7302bf51600630006fd1dac79702560c3a1a9400c2f4b5a84302daf014c4000291386dd9c70164971d89c403e966d010f300f91f5f5db002147b9f6d17019bfafb20140108218737c30218d564ed80030935122c4702bc48e08644035e06de09730041c5e91a3002537ef27b97027f184bd69402e55aa5f44302ae4b658000036a82d325c7011f95560dc4035c51fa2cf302c87f1bc1b000760fdbe1170100cd4034140017430393c300616872b980030bd156c04703edce330a4401c5dbfad573019227f3ee30016e5fa00f97031ded16a2940327cb37d04300c5c5819c0001d9b6ac01c7007b9f3ab1c40351734c68f303b9176dc5b00356fc64f5170237b2e208140155f199bfc3018b9794f58000a4c575544701cdbb07fe4403f5ce5cb17301d659207230031c387a539703f0b858ce9401cb3bcecc430267001fb80000b69568bdc7008f0279b5c400c7d3e0b4f30171b33e39b003c947d2f917015d247bdc1401ee64f39bc3025689fa218003a80829b847000315aa5244024126c12d730359996b6630026ca7ede79702d3897dfa9402ba401248430162a630240001b3839439c7008f84dca9c4031cbd94b0f302d2ec05fdb0011144ba4d1701e84d8bc0140054fb02d7c301c8149b4d8003234e0dcc4700af3d5f2644007dd0a4297300fa367cba30014e90d05b9701ecf1c2369400529800d44300ce6dcba000037a7b7405c700b9b55dadc4004db53a4cf300a0b288e1b002186ee2811702b511621414004aaada73c30370fb6f99800110691a6047026518b76a4403f756adf5730256d7cbce300305acaf2f97023a7c72829400b4d6c4704302cabc2cfc0001a35d1621c702cc0e3051c401b4f99ec8f3015cc1d425b0006955eed517033033cba8140230f1e35fc303e85b09d58003564807b44700a28ca15e44007dc558d17300afa468d23001c6efc3b39702d99db32e94018619d6ec4301ebbccc5800001098031dc70339f33295c40099167e94f303e26cce19b00198bf79d917001c629ffc1400be96e9bbc3022788994180004ea1bbd84703d6631cf244006f7a0d8d7300626784063003de9d2ec79701987ae61a940040e939a84302095198c40000eb9859d9c700e1842189c400f20b1c10f301659b635db002d46feb6d17019ba60f2014032681ab37c3018f1940ed80023b2b0e2c47021916f4864401789ce2097303bde9251a30039ff71e7b9700669f37d69401d824a9f4430000000180000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 23 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 23 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 23 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 23 72 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 584) (p := 1024)
                        (branch (a := 584) (p := 2048)
                          (tape_leaf tape sound 23 584 4096 22 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 23 2632 4096 23 (by decide) (by decide +kernel)))
                        (branch (a := 1608) (p := 2048)
                          (tape_leaf tape sound 23 1608 4096 23 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 23 3656 4096 23 (by decide) (by decide +kernel)))))
                    (tape_leaf tape sound 23 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 23 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 23 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 23 104 1024 19 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 23 616 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 23 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 23 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 23 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 23 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 23 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 23 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 23 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 23 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 23 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 23 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤23 ∧ gstep (tr (row n 393216)) (cut n+d)=false :=
  finish (q := 393216) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(23+1) = (393216 : Nat) % 2^(23+1)) :
    ∃ d, d≤23 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue17x18
