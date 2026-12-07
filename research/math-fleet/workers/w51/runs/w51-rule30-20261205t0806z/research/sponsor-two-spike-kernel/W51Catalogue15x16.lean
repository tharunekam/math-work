module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue15x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨98304, 28, 256, 0x28617f600001775313be4f801f47cb45c7026d4bdde48680e2f105edc401eeda38b52b83255bea0cf300d37bd361328206017aa1b000f217e73edf8136d8e3c117003c64dd2c3682a6f751541400361bca967b810ebd09b3c301a99d5dfa8282686afcd98003e01dfbc0cf81153c17a0470378edb7a10682424eabaa4402719905efab8198dd37b573007739cf71b280708e298e3000032ae0a95f82d7691b6f9700affb70bdb681d1268ac29401680f9cbcfb8260774bb0430338616c1f0283d0237f3c00029df554f24f83440608e1c7033531c17886827f76b791c40050dd48592b80ffb76588f3007921ece532829c5dbbe5b00374f43752df8070a8519517039662d37836836e5da568140195fcbb4a7b80168d389fc30117c28df68280512410958001b9e11b2ccf825cce087447037d7b9fd50682c13b869e44028b1f6c7bab81888df6117302846c8115b281e05acd92300307b7b3f55f81f8dad9f3970229105e79b6810f70586e940236152fe0fb82cc7a44ac4301fe14602302822d14f59800000e2f66464f8064eb4bddc7039d9a146c8683d727f2d5c4002546e62d2b80027d01d4f30236ae1cd93280698762d9b0010bd363e6df823d0963991702298727943681b9a1b6bc14026e81109e7b82b64fbd7bc300e53535328283560d4e8180029ebffed8cf82e212b598470368e77a7906815d9115b244025e8e5017ab80b4c6b64d7303746ac3c9b282d82d8c463001cf4850615f80e3855107970262933d75b680b853855a940391523b44fb82817628684302cab223f7028330e9868400027e0ed94a4f83215ab599c7036760c4508682ca14b249c40334a235e12b82671c9ad0f301b0c4c11d328398927c9db0014e3461aadf837f90732d1700faa5be2036829ce2ab601403d8cf8dc27b82d967f8f7c30130fef55e82831961d6ad80037d87c174cf8340ca976c4701384ab14d0681fbaad8464403e6d04cc3ab8128445d49730077b884adb2805aab445a3002be8bba3d5f81e1be2ebb97016bea37d1b683e5d578169400369f5698fb8119f7303443026e7006eb0282d465e7400002083c141e4f839aa14165c70244d70b0486817cec894dc401cfa648552b80d176176cf3031b87c5c132803a914681b0027731115edf83e3db47a1170348466d8c36803d2f5b741401214940367b808be82953c3031bc9305a8282ef28c3f980025631b8a0cf82b96b7300470029da1a01068103cc9aca4401cdde7f0fab802ab42995730175c9b2d1b281e0c087ae3002fe18a6495f813841a14f9702f719b09db68310d4d6e29401d8478adcfb804f4ddb1043000cf1c83f0283cce3955c0001f33a3ed24f811d5eb8c1c70295cef2d88682e7ad8b71c403fa87ccf92b81667acc28f303be89bac532825f8c5205b000621f26f2df8248aeb2b51700808c5c1836827efc0ac81403c0aa71ea7b8076fdd77fc3011e4e03568280b3d079b580028457228ccf832c488a944700471a1df50680586c993e44033b544f5bab812b45d271730310310275b280ec1fd13230038a431cd55f81091908139702899d1e19b68324b7058e94028fc8fe00fb8261f4678c43025d6bc70302839b20e3780003b271afa64f8304e0d17dc70117034b4c86823bfaf8f5c403f75f13cd2b833a66b3f4f3034295ac79328354e3a8f9b0021a64b546df826cd7e7b9170248a8aab436821c96849c14009948a63e7b834912fd5bc300bdeb5652828050564fe18000e88db4f8cf8000495df84702aee95a1906820fa72212440050683df7ab82cde5beed7300ea3f36a9b28042fe43263003b5616dc15f83dfa178279700d23944d5b683a5d365ba9401910848e4fb8371ab4a884301951a5c9702828f56466400010b0eb7ea4f82861d6f79c7011a1a37708680f4d94c69c401d60d3b812b80bd638b70f3014e7e86fd328175a2db3db003d241498adf83d9923e0d170250be150036834f93c8801402aa3daa227b83f5cad317c3030b1e32fe8280c02bf30d8003fbe6bd54cf830c51718c4700ad3ad56d0680102382e64400081e0d23ab8238c02c697303e887c84db2809fb18dfa30038036f61d5f8243ca7c9b9701bbc54771b681faef83f694017db310f8fb8235ac75144302727f7fcb028000000060000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 17 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 17 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 17 72 1024 17 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 584 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 17 104 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 616 1024 17 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 17 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 17 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 17 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 17 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 17 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 17 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 17 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 17 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤17 ∧ gstep (tr (row n 98304)) (cut n+d)=false :=
  finish (q := 98304) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (98304 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue15x16
