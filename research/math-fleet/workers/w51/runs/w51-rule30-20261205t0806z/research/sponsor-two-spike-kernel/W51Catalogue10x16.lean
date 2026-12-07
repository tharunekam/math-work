module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨66560, 56, 512, 0x11687f041000252e683b4c7035caa2e6cc400063deb65f30061905866b00024f633101701a44334531403dc635530c3038dde7bc68002e1bbdd6b470131ff48954400255720be7303a99ba87f30036927f338970182720ea7940209b9b261430149e05f0900035bff7d5cc701f0d98b24c400906c324df302ff51437eb0014cb94d3817012e197cbb1403af575e18c302d3d5ebbe80013e66d7534702548707fd44006f0d5cd6730213a184773001c2670cb09702f0c7c42f9401864029a943001e73f37100028f3b7164c700520399dcc4025df929f5f3002979ec16b000a4e3a5c0170332cfe623140171090d40c303be81c0168002cc52223b4702369393c54401417dfbee730368bf2c6f3000ba9e652897002d435f579401c54f001143010c01cdf90002f7f1a3ccc702092a3854c4025254051df3024b7664ceb0008390f1e81701da21b34b1403e139d0a8c3035b49336e80012abcae8347032a1009ed440205da98c673000e7ed9e730019ab64f209702d97321df9402c5a70559430077cb14010002d66abff4c70111fba52cc40080e5b7a5f303de6f4126b00155fb4d501703381095131401a1739570c3010697340680006873ddab47015cdeeb554403c90032fe7300a48a79bf30003da31c789703ddb6e5e79401ce404ea143033af9a2c900010dbd629cc702dc1eca64c400652a478df3000372a7beb002868216f8170292873c7b1402db09be58c303dde713fe8003c84810934700baa0033d44004bbe3f967301286f8cb730007c4446f09703f41309ef94033a67cbe94302c9cf32b100038f4d66a4c70094106c9cc403d88ec8b5f300de9f6bd6b003155e2c801702c54fbce3140369d13980c300880b1d56800061891c7b470370e5650544010178beae73018773862f3003d35cc0e89700355358979402a0b4105143022d582d390001ea9ff50cc702631d4e94c403a7eef5ddf3012c025d0eb001ce685ea81700989c048b1402a7816de8c300961f6d2e8000eaab24434703c938eaad4400a01ab60673011f05ba273003471ffc60970360b3781f9401f97104194302f9a34b410000a0897ab4c70140d1ad6cc400e395be65f30144f5d166b002b48f88101700ec25c353140137edb830c3005d1056c68003d50bb86b470062f32f954400902a5dbe73034429817f30019a8a203897013c25e9a794037b626b6143017bdca80900004cba085cc703b46c2424c401cac2d54df303311c7a7eb002e809783817022c0c17bb1400469a5118c300f9028cbe80003d9478534700024378fd44000d13f7d67303fe3a4b77300089048db097016edfb12f9402566f3ca943037cad2471000304dc9864c70324ccc8dcc402701a82f5f3009a9a1716b003eecdfec01700df2511231400722ba040c300e0017b16800145b15f3b470319b872c54403b858d2ee73032b3ae16f3001f40e742897034de2d6579403d02b4b1143014c25dcf900012f268cccc7031d6e9354c403c3ccd61df3014e3c05ceb0025f8d54e817024adb624b1402ac913ba8c30051da586e80022f5af98347029a5184ed4401e2ccc1c673017dc7ece730001d02d4209703d78804df94038b34aa59430116a7b90100037cfe20f4c7010239522cc4007abb28a5f301cef9dc26b003d895aa501702bd5e96131401bc50ec70c3008a4381068000758230ab470109d78455440280cc41fe73004f115ebf3002827851789702616992e79401b40bdfa1430015b703c90002d89cdf9cc700086e4964c4000baa028df30236f3fabeb001b3793bf81702d537fb7b14020ad95f58c3018dca12fe800183d5059347014f1d763d44032bf8ea9673021afa33b73001c97cabf09701528ab0ef94033c1a92e9430123508bb1000389cb4fa4c702c10ceb9cc40334b2efb5f3031d35b2d6b000d2fd8f80170230d593e31403da566280c3035600ec568000ae398d7b4702077118054402280ea7ae73011544532f3001294ee1e89702f91ecb97940383934b51430058dfb83900006c3bf20cc7021bd35d94c402341a54ddf3011a90f80eb00128096da8170019ff938b14019b0484e8c3021c4ae82e80014049134347032dc54fad4403186fb10673001be5c3273002558117609703aced6d1f94009358b5194302fd890c41000281ac5fb4c700805e7a6cc402f6bfaf65f3010b11fc66b000aec337101702887f505314009d1fa930c301efcfdfc680028200396b4703b0e76495440330d38cbe7303bfcb7c7f3002459297389703aa65daa79400bcb8ae614301410e83090001564f795cc7035ec27f24c4038ea1fe4df3033631ef7eb0012f983138170363cc08bb14015381ca18c300f0554fbe80009f04135347017d2fcbfd44026f8d00d67301547508773001683990b0970029b0382f9401702bdda94302f635077100027cd86d64c701f0bf25dcc4029c51ddf5f302b9d57816b00399e111c017023772d2231402da200140c30095e52c16800221de863b47023e6fefc544030866e7ee7302f793a86f30030f095928970035ec63579401291644114300267b51f90003e40e57ccc702a4f09454c40337cbc91df303e7dd70ceb0004d8c9de817025d3e874b14028e13c4a8c300e32eb76e8002b67f72834701271795ed44011004fcc67300953b05e730010a7a1b2097034ce08ddf9401de3069594302a286c0010002ea18f3f4c7002294092cc40141ceb3a5f3036e7a3d26b00001f031501702ec5639131401a67b4170c303697278068002e3b519ab4702af18bf5544037fad76fe7303f6b4b5bf3002c004a0789701eeba71e794004ef5b2a1430259d3e6c900010c92e69cc702bb3d7664c400d11f638df30002cd2bbeb0010ca8baf8170313e7907b1402be0dd258c3003c4acffe800239f67493470055b9873d44011472bb967302bb81a8b730014eeceaf09700e93e1def94015029afe9430105ac5eb10001fb06faa4c702cd21489cc4029f423cb5f303514c1fd6b001d308588017036912b0e314000ed55580c303fde0d95680021718387b470239f69105440237954aae730124d5422f30031d0374e89702f3a48c9794034fd2e4514302408b593900006c58690cc7023b786294c400c76841ddf3020fd4810eb001bfcb5aa8170214fbc08b1401756599e8c3005516012e800203a2f04347011bd926ad4400559db20673034e2ea62730022a0228609702fe90f41f9402d2e66019430241428741000264f60eb4c7003f9c716cc400ff284a65f30347709566b00347d214101702495e5753140297c21c30c30346d802c680018c92ec6b47006f953b954400f4cf29be7300471c757f30035e0334389700066eada79401f94f2761430333ccec090000efeffc5cc70013bc9024c403fb7c414df301086b267eb003255f5c381700533603bb140361bc8518c302e74210be80033a979453470066f024fd4402d613c3d67301e783d77730011557c1b0970296e2952f94007e74f0a94300839b8871000106e28464c700d8ef84dcc400841f5ef5f303a2333b16b0032ce8aac0170038729d231400916ba440c302360c3f16800287547b3b4700eeb9eec54402d9ba96ee7302aa45156f30016fd33028970144204a57940268bd2f11430175f328f90001af50f8ccc70223500f54c403e7d0ba1df3032453b9ceb000b37ef0e81703ded9264b1401796a1fa8c30090ed546e8000bff5558347033635f8ed4400a0b1f5c673017f53b8e730010e082820970319b920df9403e96b4e5943024db0e50100024ef73cf4c7001ea62e2cc400c1ee6ca5f303aa5fa026b00221a236501702020682131401a2b02870c301448f250680010c3b54ab47025b4900554403292d35fe7301bebb92bf3003a4cccd78970248c24ee794026dcffba1430276f64fc900025c76639cc700caa39d64c402419d568df300693a8ebeb000a5b9f7f8170274aca77b1403e4bb1b58c302f900f6fe800149ce199347030085a23d440397f6f69673037678f7b73001cf1317f09701fbeb6cef9401ae7f3ee94302fa7557b10001262b33a4c700c0d6c79cc4002fb0cbb5f3039ba0aed6b00192d72b80170048ff4fe31403d3026e80c301043a785680017237f17b47017d8ae4054400c8902bae7302b5238f2f300377d0e5e897005ba51f9794012b035f51430069311c390000d0dc060cc702bc78e194c4009ca848ddf3025f13ac0eb000135fc9a8170375461f8b14030a8c70e8c302004ed42e8002e43ec7434701713fdbad44001856e50673032d4f2727300093a93b6097030adda91f94028278f919430000000041000⟩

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
                        (branch (a := 328) (p := 2048)
                          (tape_leaf tape sound 21 328 4096 21 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 21 2376 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 21 1352 2048 19 (by decide) (by decide +kernel)))
                      (branch (a := 840) (p := 1024)
                        (tape_leaf tape sound 21 840 2048 19 (by decide) (by decide +kernel))
                        (tape_leaf tape sound 21 1864 2048 18 (by decide) (by decide +kernel)))))
                  (tape_leaf tape sound 21 200 256 13 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 21 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 21 104 1024 17 (by decide) (by decide +kernel))
                      (branch (a := 616) (p := 1024)
                        (tape_leaf tape sound 21 616 2048 18 (by decide) (by decide +kernel))
                        (branch (a := 1640) (p := 2048)
                          (tape_leaf tape sound 21 1640 4096 21 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 21 3688 4096 21 (by decide) (by decide +kernel)))))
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
    ∃ d, d≤21 ∧ gstep (tr (row n 66560)) (cut n+d)=false :=
  finish (q := 66560) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(21+1) = (66560 : Nat) % 2^(21+1)) :
    ∃ d, d≤21 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x16
