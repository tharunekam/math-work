module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1024, 56, 512, 0x268a690010000c2d583f4c7010e24992cc401d7e8e3a5f302e8aa2d26b000d840c1501702f7032913140271673170c301e0e608068002aa6a89ab470350bb0f554402897526fe7300abc385bf30029c9c7078970324e921e7940326f0c2a14300f20836c90003c02ab69cc701ee7d8664c4039375538df30276aadbbeb000732ceaf81703abdf007b140364bea258c3015f083ffe8003729f649347012426173d4401b691ab9673034dadd8b730037c9ebaf097021d27adef9402a850dfe94303aa98eeb10003c349aaa4c702c730789cc402e3550cb5f30085f36fd6b001d7b488801702795220e31401958dc580c300ee35c9568002c870a87b4702e79f2105440388493aae730343f7f22f300297eae4e897015f6cfc9794008fd634514302bc44a9390000cd3d790cc7004a5a9294c4006f9091ddf300f00ed10eb0013c7d4aa817007277308b140040e0a9e8c300fb5d512e800010c6804347015823f6ad4400731282067303175396273001e864b86097034bad041f94030e7130194300cdd2d741000215621eb4c7003d9a016cc401b163da65f3000fc04566b0013909e41017002878475314008e2a8c30c302421572c680014ea0fc6b4700eb624b954401af4439be7301b1dbe57f300144c2043897018cd47da79402cbf2b76143002f91dc090002f76b6c5cc70028054024c4016358914df302f8e4567eb0036d4e2c381703e10333bb1401aaab7518c302bc3500be80027a8904534702e8aed4fd4401a65353d6730111c447773003d5a891b097006eda452f9403d04080a94303b82438710003f47e3464c700a2ed94dcc402d078aef5f3025ef6ab16b003c6125ac01700f718cd23140369ebf440c302e52cef168003e2a6eb3b4703a3223ec54401671566ee73010e52c56f3003a351802897020aff7a579403542a9f114301d5db78f900013559a8ccc701c6f4df54c4018187ea1df301b8baa9ceb0008df6e0e817019877964b14013bc14fa8c301e99be46e8001aaa605834702d48be8ed4403703cc5c673006098c8e73001114038209701d81c30df940102309e5943036b0f55010003c0c1acf4c703a01d9e2cc4017694bca5f303d4665026b0021528a65017009a5172131400efbb7870c3019f1495068003336cc4ab470029bb305544025b7a85fe7301f48de2bf3002d685dd789703efc93ee794013a822ba14300a67c9fc90002b543f39cc702048a4d64c400af76468df30318229ebeb002a201a7f817012413f77b140142f64b58c3021c5ec6fe8003fc27699347012a19d23d44036e680696730074d327b73002d512e7f09700c4683cef9401f0fd2ee9430138e3a7b100004b0863a4c703f873f79cc402ad2f5bb5f301ddc89ed6b0032e16bb80170261dedfe31403f092fe80c30101c2085680003cbbc17b470190ee740544035ef43bae7301ea97df2f3002946475e89701067d4f979400c22a4f514302473c2c390001c2a0160cc70397089194c40094f9b8ddf302e3da5c0eb001b087d9a8170200320f8b14027a6480e8c3004e90042e80004bc5b7434703ea9eabad4401c0191506730162ddb727300037664b60970136b7591f94014f27a919430202c030410000601343b4c70055616e6cc4026f312b65f3014fcf9866b001901e731017020a80f4531403e19e9530c301c0963bc680026cc31d6b4703f1030895440224a3e0be7301647e687f30010d15b338970226a94ea79402e655726143008e3c1f090003990a3d5cc703efc2cb24c402b8eff24df300b7a6037eb00100890d3817013841bcbb1402fcd89e18c302af31abbe80017d1697534703b58fc7fd440362d49cd67302e269c4773003d8d34cb09703826b042f940233d669a9430137bfb37100024f3cb164c702e81ed9dcc4008b49e9f5f303a9172c16b0039cb265c0170297f026231402522a4d40c3018742801680020625623b470147b3d3c5440243f33bee73027e37ec6f3002959925289702ea9e1f57940199e1c0114301a9d88df90000226563ccc703cd927854c40384ee451df3003f0aa4ceb0010d2a31e81701cec4f34b1403394410a8c302f457f36e8000197fee834700dfa8c9ed4400e74dd8c67301f01319e73001ecc68f209702ac56e1df94016bc445594301deef54010003ce4d7ff4c7033a26e52cc402fc4577a5f3023bd48126b0027f448d501703ff81d5131402e4915570c302578a740680003a2c1dab47000e3dab554402ae82f2fe73023fdeb9bf30017f1d5c789701b962a5e79402e9690ea14301e70ae2c9000105f8a29cc702fed08a64c4014d3b078df300d56567beb000e92ad6f81703a8f47c7b140192397e58c300646a53fe8001f4af50934702b35e433d4402dc4fff967300f3e24cb7300339be86f09703e96bc9ef940298018be94301528172b1000369aaa6a4c703f5f32c9cc4006e8788b5f301638a2bd6b001e9456c80170032487ce314037c5b7980c3009abddd568001d181dc7b47004a7da50544010f2efeae7302e996462f3002cb5a00e89700cf899897940384b450514302b85a6d390000d6ae350cc7002dbc0e94c400c70d35ddf30112891d0eb002902d1ea817039153c48b140092e1ade8c302cc6aad2e800228b764434700b90f2aad4400ccc076067303d48b7a2730013bafbc6097003674b81f940000e9441943008e890b410003cc743ab4c70047dfed6cc403a6ff7e65f30352411166b00161e348101701ada3035314013bfe7830c30164d896c68002e2c8f86b4701e9526f954400d3e51dbe7301d15dc17f30019d42e0389703166c29a79403b42d2b614300791168090001a1f1485cc7009566e424c4034fef954df300c40cba7eb000ade43838170373efd7bb140162ca1118c301ec624cbe8002cf28b8534703f8f638fd4400bef637d673031ba28b773002af49cdb09703bca4f12f9400c44ffca943036f9c64710003dfec5864c701987408dcc400a7c8c2f5f300d3cdd716b001d66b3ec01702431ad1231403b6e96040c30018f23b168001bfcc9f3b470136f7b2c54402d42d12ee7303b93a216f3000ce93342897008a7096579401a58f0b11430027339cf90003930a4cccc700f5905354c4006e11961df3018b1745ceb0007bda14e817039241224b1403a2e57ba8c302ca43186e8001a64539834700c76044ed4401d0dc01c67303a98f2ce7300023cc942097025cbac4df9400ce24ea594302566379010001b27760f4c703b4f5922cc4005665e8a5f302519a1c26b003bacaea5017016cedd613140233862c70c30365e2c1068000f00cf0ab47036122c4554402bf9f01fe73039d5a9ebf30021d3c9178970048b5d2e79400b7c31fa14301e288c3c900038cbd1f9cc702b6d00964c40385f1c28df3009ff83abeb002edc0fbf81703c839bb7b1403e4e11f58c3033049d2fe80024b1ac59347011725363d440074942a967300a641f3b730036f16ebf09701f31870ef9401e73ad2e9430125954bb10001976c8fa4c703d97c2b9cc400f498afb5f300ea69f2d6b002375fcf801702d01c53e3140217dba280c301c9892c5680007af64d7b4701a36058054401c365e7ae73015200132f30029328a1e89703cb110b97940269038b514301c39ef8390003bb99320cc701fd239d94c402914714ddf3029f3e380eb00283ce2da817003388538b14014f0244e8c3033f71a82e800164d3d343470109e18fad4400a5eef10673000d0b032730035887d760970140f02d1f9402333675194303f50ccc41000355471fb4c703e1ee3a6cc40085476f65f3016b2d3c66b002b82af7101701054f105314006a79e930c30285059fc68003fd67796b47005ceb2495440199efccbe730200463c7f3002b597d7389703f9121aa79400415eee6143009e16c30900026845b95cc701f8ed3f24c4018ef0be4df3003e5d2f7eb001ea39f138170130cfc8bb14018cef8a18c302c57b0fbe8000e675535347025df80bfd4403069540d6730109d4487730012dff50b09701a8dff82f94011a751da94301a654c77100010aba2d64c700ec9565dcc40327b21df5f3012db13816b003c43ed1c0170357739223140195154140c30044be6c168002a718463b4701098d2fc544009eb827ee73034f21e86f3001a8f819289702d99ba35794009ee184114301c3a091f900006bcb17ccc701587cd454c401ef0f891df3028eb6b0ceb00260e85de817038f08c74b1401d21a04a8c3000d5d776e8001ee36b283470309f6d5ed44027138bcc67301a6aa45e73000da245b2097006822cddf94032a732959430000000001000⟩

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
                    (tape_leaf tape sound 21 72 512 14 (by decide) (by decide +kernel))
                    (branch (a := 328) (p := 512)
                      (branch (a := 328) (p := 1024)
                        (tape_leaf tape sound 21 328 2048 18 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 21 1352 2048 19 (by decide) (by decide +kernel)))
                      (branch (a := 840) (p := 1024)
                        (branch (a := 840) (p := 2048)
                          (tape_leaf tape sound 21 840 4096 21 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 21 2888 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 21 1864 2048 19 (by decide) (by decide +kernel)))))
                  (tape_leaf tape sound 21 200 256 13 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 21 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (branch (a := 104) (p := 1024)
                        (branch (a := 104) (p := 2048)
                          (tape_leaf tape sound 21 104 4096 21 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 21 2152 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 21 1128 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 21 616 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 21 360 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 21 232 256 13 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤21 ∧ gstep (tr (row n 1024)) (cut n+d)=false :=
  finish (q := 1024) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(21+1) = (1024 : Nat) % 2^(21+1)) :
    ∃ d, d≤21 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10
