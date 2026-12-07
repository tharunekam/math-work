module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue13x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨73728, 28, 512, 0x3dad320480003fe8a42164f80c50b4c6dc70152d5adfc86823d636025c401acc9d4dd2b81bb3e6b64f301506c324932803bb659a9b000961d2bb6df8191580589170035838d8436805a7b74ac1401122882ee7b80119ecb6bc301d520f7a28282f86e9b318002e3824148cf829d570748470232b2ed0906807e647542440079d64f47ab815d01ab9d730215cd18d9b281d28325763002194f17915f821725e2379702b9ab02c5b6830a83140a940033cd2fd4fb81ec18faf84300cb6ec1070281f5647cd40001ec47657a4f81d5b4c029c7031da0a7608682be1acc59c401ae15cf112b812da590a0f3039a9b476d32831aec0d6db003a407ef9adf82e72ab93d1702a1765f103681bd1c07101403748994327b808b4a5207c303054cacae8280f7c36f9d800276611a04cf83a219965c47015f1e761d06834815a1964402ba069453ab809d0c9179730094c0683db2810a917e0a30039308348d5f81b3967b2b97015cef0f61b6801689c4469400386c2d28fb822da010a44300743fd0fb0280dafb8c900003db34294e4f83397f8e55c700aad5e0948680ef3f6c3dc4035a3bd8e52b8281aea2dcf301de82849132800f9372b1b003e63c0c8edf80bd7e43f117036d1dcb9c3680edd5e5241402a201f5467b81754da143c300b755ef0a8283f2ebc98980007077a570cf83fbe681d04703c90d68b106819858fd3a44015435d5dfab81dcafa705730340c6ae01b280609bb21e30009656b2f95f815d9b0a7f97032a9f98adb6827bca1ab294024bacab0cfb8020d299c0430224eab78f028177bc1a0c0000ee7ed2224f81bec9f231c70282fe7ba88683a17faae1c40208ab99092b80dd7c7d98f301a97980b5328043b1ee75b000cfc21742df82f14e55e517032e34736836809b03d93814035a66301a7b83b9e3870fc302ef9a3b26828178648a05800391fc70bccf80fbb08ba447016ba94525068082712eee4400d6d00fcbab8013066a017300890e2c65b282c06d34a23000a30551a55f837bbc6e8397017c6f9de9b68300eb3a9e9402b25b8970fb83e249a85c430389698b530283a380a1280001e10b2d764f82b6487dcdc70253b2c6dc8681ec08f085c402019209bd2b83a43ffe44f3027b08b2e932806df77b09b00028fd6196df8128168b2917021fc8d8a4368220e9440c1403311c20ce7b814385e7cbc302e0497dc282827a3de25180032e682368cf806e794ca847010c8f62690681a06b58e244019eec7a27ab83ab69333d730305cce439b28263322e963002178563b15f81a944cf9797029ca8df65b6804b4b116a9402c3f62af4fb802d4bb418430085d557e7028213cadbb40003cf46c0da4f81cccd47c9c70265f50dc0868076c60a79c401060054f12b83751bd700f3012b54b68d32804eab36cdb000128b92badf80dcbac19d170368d2b43036824cfec0701400deab72527b816908cbe7c303d70dbc8e8283a20ce53d80001bfe95a4cf8264e4713c470177aa9fbd06829923c0b6440219a3e6b3ab80d70d7b5973029d67e85db281a02fd02a3003d6115a2d5f836fcdea8b97032b641841b680efb15f269403652f8fc8fb8112b84e044301e71d4f5b0282c67695b00000ab7488ee4f828e2ce775c701eabb8474868177ced89dc401f91ce2852b8081a6dd3cf30328086f31328003d5ca11b00039ee40eedf802f9f10111700422671bc368083037e8414018e1c84667b8212b4afa3c301d33e2d2a8281b5f58e298003ceb40c90cf80e035aff0470174d28f910681d21382da4401d7fb9c3fab828dfd56a57302780e4021b282fc309d3e300094bac6195f819cc073df97018365a18db6806e9c459294006d7912ecfb811bd45fe043020d440a2f02820b8a66ec000159c00a024f80e4a01e11c700b095c50886801438eb01c403ce3568a92b811c08ddb8f3039409719532817ab98495b000c07719e2df83d6bab6451703014271883683e3724618140031dbc93a7b825508c9efc300f9d3a70682834fbef2a580022e25b71ccf819ebe0d44470306f9ba0506806d037f4e440000ba156bab80b7a1aa617302d464a585b281ee69000230001fa421055f81ebc447e397030e3e2e89b6801085a1fe9402d3ce9210fb822a8fb6fc4302df1040730282fd5582c800013c4a4c964f833633c5edc703f3ca907c86823dac27a5c403aadbe95d2b82e864d9e4f300178658c93281d393ae29b0035e9e1436df8396d66d0917030410d40436804658d02c14004f00526e7b83551d4debc303adc00a228281eee808b18003cb3256c8cf817dbafbc84703a5b01489068041baadc244019f0f27c7ab8214a3da1d7300ae524059b28320bacef63003a27171115f83eadef1b79702da3ff045b682e3dd798a94003b356e54fb83458bcd784300ddb965870280c491dc5400001d5adafa4f80ef73a9a9c701be2683e08680da2b06d9c4022df7b2912b83bd64ee20f3025bcbb8ed32825e497bedb0028845581adf803d058fbd1700c40a2e903681ed814d9014005ea003b27b835795b787c3003fa1602e828307577d1d8000b832f284cf83ebc0f8dc47034269de9d0683ae24d9164401347d45d3ab821a8931f97303d04259bdb28392f2a28a3003aaaa1a0d5f832170a9ab97013137e1e1b681e8a7f4c69403b76bcda8fb819cefa9244301ebf2647b02815b24a410000395c6bace4f80702da9d5c703d40e3d1486833e2041bdc400717940652b80057ac55cf3008e73061132810eaa3331b0027d4b880edf81f9c0ab711703ae41d61c3680c9f26ba414007b282cc67b81632dd3c3c302775ac68a8281e155cd098000ac9f45f0cf802537d75047001be427310681d65a53ba440056778c5fab81f16082857302f879f081b283a53da29e30032a438e795f8371b4dcff9700988e442db680c3e31b3294003c374f8cfb82daa492404303b00df20f02834fdfa28c0001f3ac0da24f810dd752b1c701b8f7d3288681cc6ffd61c402c3227e892b83998c7418f3014109fd35328026e041f5b0025969d0c2df816842776517037e07cee836817adfd0b814020f3f229a7b830676678fc300ba4224a682838758f0858002ad27ba3ccf82bcbff52447034b6a0aa50683a14ced6e4400ef56304bab8392b1ba817300dbd392e5b28131ff5622300104da13255f81e885ce03970273d00569b680ea3ff41e9403bb3312f0fb83547dcddc43019ab975d30282520652a800008a8c3af64f81a0158a4dc7014e315a5c86818f4bb705c401e0cdae3d2b8105c65bc4f301660fcd693280aeda9d89b002f7e72716df8245fb29a9170199b7bf2436803ce47f8c1401aa134e4e7b83e2f8d24bc30033706f4282818ce1e4d18001c6034be8cf81dca8922847008e9255e90683f8bfe96244024ce87aa7ab81335dffbd7300c84a60b9b2803a504216300008ed47315f814bb7bd1797012ed697e5b68228d375ea9403ed7e9a74fb81847ae298430225eb51670281d9241f340003e97c675a4f8029043549c70377b3a54086810c282cf9c400cae3b4712b81bc63e180f300a3c9a50d3281c1765d4db002dbc0293adf801043151d170109f7edb03682825889f0140019c596d27b81d5adf667c303921b370e828228b3e6bd8003aa378824cf823ba2e2bc47006c07693d06809fd27636440119a22c33ab81730748d97303a8290dddb2825fcaddaa3001ff738aad5f82189f730b97014558d0c1b680b68d51a694029534e048fb834b240c8443034e8de3db028076d72f30000136f9206e4f820bb6cbf5c703cd1c07f48681120a611dc40206bffb052b8338488ebcf301ec425eb1328105adeb91b002e3e2ce6edf804117349117037d6ded3c368023650a041403599b89e67b82a6d0b923c30103ff59aa82821ac995a980016be64310cf81a0a9897047018a922f1106824a2fd55a44037f5e3bbfab80de4983257302bb728ba1b283882e2ebe3002d46234995f8370b9a15f97010fbe890db681beb014129400f13d346cfb8382516160430399f4eaaf02805df9ff6c0002a5bc65824f83e8a31891c703e1e2aa88868025132081c401d255b7292b81d7c71938f302f8c1341532809af99315b001a8c40562df82e43bc2c517034761690836828b2ced9814036f1f3aba7b82b92daa6fc303c0e76186828320c4cd25800364022a9ccf83a0a408c4470146f6f685068124679cce4401be59adebab811eeb70e17302f3bff805b2826438b382300082c223855f81c39fad6397013b3b7209b6812e7d387e940300d7a790fb8258e4e27c4303020fcff3028000000048000⟩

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
                      (branch (a := 840) (p := 1024)
                        (tape_leaf tape sound 21 840 2048 17 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 21 1864 2048 21 (by decide) (by decide +kernel)))))
                  (tape_leaf tape sound 21 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 21 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (tape_leaf tape sound 21 104 512 13 (by decide) (by decide +kernel))
                    (branch (a := 360) (p := 512)
                      (tape_leaf tape sound 21 360 1024 16 (by decide) (by decide +kernel))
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
    ∃ d, d≤21 ∧ gstep (tr (row n 73728)) (cut n+d)=false :=
  finish (q := 73728) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(21+1) = (73728 : Nat) % 2^(21+1)) :
    ∃ d, d≤21 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue13x16
