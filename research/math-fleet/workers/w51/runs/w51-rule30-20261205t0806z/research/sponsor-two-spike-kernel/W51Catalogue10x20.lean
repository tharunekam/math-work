module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x20
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1049600, 56, 512, 0x3e493f4010003b07cdff4c702fa0dc52cc403db9bd7a5f302ba07a126b000ab8aed501700e509b513140310adb570c303f44f9406800061f5fdab4702f9014b554402d96812fe73005d2519bf30035fe73c789703303b45e794010ca6eea1430379da82c900001ee0429cc701f732aa64c4001cb5278df301fbf247beb0007424b6f817009a631c7b1400992b1e58c302974c33fe80039427f09347010a93e33d440125b51f967303d963ecb730021abca6f09700afe1e9ef9403999debe943030a1512b10001932d46a4c7011ad2cc9cc40349ffa8b5f302588c4bd6b003248b0c8017018e1fdce31401c76f1980c303a474bd56800028c6bc7b470007c2c5054403539d1eae73014eaba62f3003cf5d60e897009bba78979400d7e4f0514300cd614d3900036606550cc70167876e94c403205315ddf3027004fd0eb000dd6fbea81701ba9ca48b1401c428cde8c303642d4d2e80035861444347024d4a0aad44015bcad60673026f561a2730025d825c6097035285581f94021d9524194303acc8ab410003680e1ab4c7025a31cd6cc4009e179e65f300fcb9f166b003640a281017033850e3531400ac899830c301023136c68003f363986b47007979cf954401863afdbe7301bedce17f3003ba5e003897034c3e09a79403a7b94b6143033d8748090000399d285cc70235be4424c40089edb54df301fb235a7eb002a7b5d83817022839b7bb14013dbd7118c301a847ecbe80034acb185347032184d8fd44036c69d7d673039706ab773002fbb5adb097031941912f940306621ca94302af2b04710000dc9ef864c70391e7e8dcc402b949e2f5f3011a717716b00245711ec0170268eab123140227ce0040c30102ef9b1680016383ff3b47011e36d2c544017c05f2ee730397fb016f300219d294289703572af6579402771a2b1143004194bcf9000039c7acccc7010862b354c4012150761df3003a2725ceb003dd9834e81701eb2fc24b1401920ddba8c3029bd7386e8003c7b1d9834702fae8a4ed4400e94ca1c67302e4c44ce73003855334209703222be4df94015f3c8a594303448c590100007db800f4c7037b5cf22cc40300a2c8a5f302f63a7c26b00347ddca50170200a8f61314024037cc70c300e83de106800362cd90ab470345f2a45544039104e1fe7302b3c97ebf3003426971789700d05fb2e79402a14bbfa14302c431a3c90001c556bf9cc7039782e964c402984d228df302e7c81abeb003923e5bf817000ee25b7b140247f5ff58c301cc26b2fe80024612e5934702e0ec963d440032c40a9673031e1d53b7300143c34bf09700b8e990ef9403e9f5b2e94303a9d6ebb1000045902fa4c7033ce80b9cc402ddcf4fb5f3017c2a12d6b002f5ca6f80170194bef3e31400574ec280c3011eebcc568002b96fed7b4702081c78054401a3ba07ae7303b529332f3003431581e897035404eb979402079a6b5143004219d839000114d1d20cc7018c40bd94c400898fb4ddf3039e99980eb001e665cda817018089338b1402321964e8c3008cae082e80026221334347005687afad4403a89b51067303b82c23273000d6cff7609702f594cd1f9403b952d519430333fd2c41000242f7bfb4c7037d199a6cc400c7e34f65f30319219c66b0028d2d5710170051b7f05314005d4b4930c300f30e3fc68002aa07596b47032a29c49544017ffe2cbe7301f70b5c7f30016ec1f7389703f9303aa79401b7d14e6143016363630900032124595cc701c7035f24c402ba4bde4df300cdb44f7eb003e65151381701f56228bb14016e22aa18c300aaea6fbe8000d7c833534700c7b4ebfd4400cd0520d673027bb368773001e39870b09701e11c182f940355623da9430144ce277100032897cd64c7022601c5dcc40007d5bdf5f3005e225816b00257ee31c0170097227223140363616140c3012af44c168000572a663b47022f758fc54403884347ee73005a96886f300043e1f9289700ace2435794000ade24114300072531f900031f09f7ccc7000ad5b454c402730be91df300a48f10ceb00190647de8170342ff274b1403801864a8c303c1d6d76e8003344752834701703875ed4403aea59cc6730308e225e730015450bb209700f8382ddf9400a99849594302f1dca00100032376d3f4c701de17692cc40007d253a5f302c6585d26b002dd9351501701efa91913140031d36170c301caabd80680031b7e79ab4701cec65f5544019cefd6fe730299ee95bf30038a3c007897013eeed1e794016475d2a143032d8086c90003cf17469cc70392ef5664c4020da9038df302e331cbbeb0039a205af8170164eab07b1401e8b8f258c3000947affe8000c162149347032196673d440113de5b96730085f9c8b730025b230af097035e6e3def9401b8fa0fe94303ec8a7eb10001a8b5daa4c70288e0289cc40267b69cb5f303969c7fd6b000e74e38801701426310e31400696f7580c30342c739568001b768587b47024d71710544020cc86aae730159baa22f30007d3f14e897026bb8ac979400b26f4451430077eb393900030bc1c90cc700b57f4294c402dce9a1ddf3031e85e10eb0014818baa81703d1d8608b14034cdf79e8c3010983e12e80038ee210434703c7f946ad440183d8d20673010c64062730003b1e48609703555b141f9402b4c5801943004262a74100009ecd2eb4c703a601116cc40129de6a65f30141a7f566b003936e341017033c70775314022fd2fc30c301cb19e2c6800380050c6b4701a25adb954402245789be730117b3d57f3000a310d43897009352cda794020e0cc76143038aa5cc090002b6165c5cc7002e49b024c4019ea0a14df3031540067eb00177a23c381703b2bda3bb14019c022518c300dbfcb0be80009695f45347025817c4fd4402e65763d67302ab41f7773000b3a121b097030881352f9403b38cd0a94301ddcfe8710001e1d06464c70345a8e4dcc4004659fef5f303c4069b16b0007745cac01703850e7d23140132218440c300469c5f168000877c1b3b47022379cec5440045bff6ee730350f2f56f30010162102897024559aa579400f14acf1143014df808f90002d95198ccc702afecef54c403fb9d5a1df301ff9e99ceb00068ba10e817026a6b064b140287627fa8c303d8cb746e8003bcae358347003addd8ed44015b7c15c67300642dd8e7300395630820970059c400df940205f9ae594302cf404501000038ec5cf4c7023f5ace2cc40042000ca5f30127868026b0008ccb16501703464a6213140008714870c301a6e38506800078a0b4ab47017e95e05544024b6855fe73018a84f2bf30034cfaad7897020c78aee794005fa69ba14302e0fd6fc90002c027039cc70205afbd64c403c62b368df301e4a3eebeb000241017f81700a2f4c77b1402fa97fb58c302009e16fe8001de3e399347027120423d4402f3db56967303ba5097b7300145e2b7f09701713d4cef94018b025ee94301b1b677b10002988e53a4c7024899279cc403f8006bb5f301e124ced6b0025d1b0b80170290bdefe314008b87ce80c302b0d758568003a7c3517b4700c5c90405440039c18bae73034702ef2f3003af5105e89701c9c17f9794035af27f514300f306fc3900027720a60cc703ee724194c401bc5168ddf30163d2cc0eb002f65569a81703f4d5bf8b1402a1df50e8c30139bb342e8000d730274347038293bbad44007ccd0506730336adc7273002fdc85b609702efa5891f94035947991943039a1260410000b2e233b4c7009a673e6cc40257737b65f30091fb4866b0006b8223101701260544531400468ca530c302c31c2bc680035cdc4d6b470079dbf89544032992f0be730355d9f87f3003ac890338970101e35ea79400d45602614301b6ea6f090000e321ed5cc700e05e9b24c400da3ca24df303e96a737eb0037090dd381700e1cf8cbb140297164e18c30140611bbe8003475c27534703a27077fd44014e734cd6730009381477300081627cb09702a900942f9403b4d099a94302c6f563710002a4d76164c703b63a89dcc4004a3cd9f5f301082f9c16b00019bd75c0170089ac96231400cbc2bd40c302b21b301680025a93523b4703f6c323c5440123ae2bee730061db5c6f3001e5c475289703e7aaaf57940038d15011430201885df900027c8a33ccc701efcfc854c401e2b1b51df300ad28b4ceb000cd7f61e81701d806034b14025be600a8c3015223e36e8000ab61de834702285079ed44020aab08c67303bd3f69e7300036283f209700124a11df94022b415559430000000401000⟩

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
    ∃ d, d≤21 ∧ gstep (tr (row n 1049600)) (cut n+d)=false :=
  finish (q := 1049600) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(21+1) = (1049600 : Nat) % 2^(21+1)) :
    ∃ d, d≤21 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x20
