module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x05
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨36, 448, 512, 0xb2700000090049b1c41a0901a2bc340c090321bf274e0900e99617400903387fefda09024321edcc090268f14e0e090371dc3f000900ec3c9f1a0903b79d7b0c0900b0b9e04e090253329a4009006c3edcda0902d3d49ecc09026126ed0e09012b5a2e00090222ab4a1a090160344a0c09023d5ed94e0901842fa5400903f0d255da09010644f3cc0901e7c8a40e09015916c50009015e46b51a0900bfc6a90c09008e7be24e090071b8d4400900d1125ada0903206b3ccc090253ef7b0e0901caeb18000902421a6c1a0902eb04fc0c0900ba26ff4e0900ae3eef40090316dc57da0903ebe315cc0902c39a560e09005620f70009023008571a09028bbc330c090311aaa84e09014da7f2400901d39d44da09004323b6cc09000677c50e0902ff6b26000901db56821a0901db81820c0903d18bf14e090106b4cd40090037ccadda090211128bcc09003a435c0e090259c7cd00090020008d1a090395fed10c0900a537ca4e09031510dc40090225e132da09017e4804cc09022a31430e0903764ec00009021eae841a0900c8b0740c09017eea674e0902adba574009000015afda0902ea9aadcc09006f000e0e0901e1ccff0009038c3f5f1a0901c5613b0c09019968204e0902d0bc5a400901ceab9cda09002ba9decc090280b7ad0e0901ac346e0009010ca70a1a09000aec8a0c09031d41194e09008f23e540090366f995da090340d3b3cc0900f057e40e0901f68605000903935f751a09004248e90c090147ab224e0903b6431440090341dd1ada090049a47ccc09035e543b0e0900d42058000902969b2c1a090028f93c0c0903ae7fbf4e0900d6302f40090278f897da0902581455cc0902f0b0960e09007fa137000901b51c971a0903667cf30c0902ac12e84e0900c8ed324009010f6a84da0900c440f6cc090191ab050e0900567d660009029071421a09020c42c20c0900f7c1b14e0903d2038d4009038e6d6dda0902121dcbcc090317331c0e09000f0f8d0009038e60cd1a0901fa04910c090108850a4e0902c8181c400903d96172da0901428144cc09007a1c830e0901769780000903f954441a0901cd09b40c090208fca74e09032d6797400901c69c6fda0901c3446dcc09011203ce0e0902aa99bf00090364411f1a090283d5fb0c09010d50604e0901ba9b1a400900aa1b5cda0902f8ad1ecc0902242d6d0e0900372eae000900dc9eca1a0903bacaca0c0903f4a5594e09038f4c254009016245d5da0900873173cc0901d5df240e09035b5a450009024dd5351a0901e9ce290c090335e7624e090225f154400902423adada0901dbb9bccc09003182fb0e090151c898000902eff5ec1a0901d9c17c0c090094e17f4e0901a6a86f4009035c17d7da0902ca8a95cc09012f5cd60e0900b8a97700090086b6d71a09034cb6b30c09027a5e284e0902232c724009032de8c4da0901c47636cc0903bb5c450e0901e18ba6000900cbae021a0901c5a4020c09022227714e090016a94d400900cde12dda0903d1050bcc0900d5e3dc0e0901c84c4d000903266c0d1a0900b7bf510c09015e934a4e0902caa05c4009038a6cb2da0902826684cc0903bdd5c30e090384ee4000090388f8041a09035e5cf40c09002ac6e74e09026a18d740090360cd2fda090055e22dcc0903cb1f8e0e0901cc7e7f0009004d41df1a09038162bb0c09017864a04e0900999cda400902c8dd1cda0903bc495ecc0902b58d2d0e0902bd4fee00090303bd8a1a0903a7930a0c09008ccf994e0900859565400901d2a315da0901bfb333cc090386c3640e0902ad8f8500090372fdf51a090213dd690c090255c2a24e090034df9440090112389ada09039da3fccc09007794bb0e0901ffd2d80009009a2dac1a09028f2dbc0c09037ebd3f4e09022a91af40090144a017da090235eed5cc0903fe3d160e090374f9b7000901180b171a0903216b730c0900a7c3684e09017157b24009034d4804da09029d6676cc09027293850e090230ace60009024d14c21a09038dbe420c090309d0314e09030e050d400901d42bedda090262074bcc0900c93e9c0e090250890d000901e6794d1a090122c2110c0901f3908a4e0903604b9c4009028b3df2da09032042c4cc09031ae5030e09035f3e00000902f3dfc41a0903fe02340c0903bd1d274e0900c4541740090213edefda090320d3edcc090173e74e0e0902bc7a3f00090230ea9f1a0902b0537b0c0900358fe04e090056149a4009005d84dcda090236b69ecc09005ab4ed0e090335942e00090122ad4a1a090124e64a0c09022690d94e0901dc1da540090006b855da0902b4c6f3cc09017d96a40e090346ecc5000900966cb51a09025698a90c0902a4a1e24e0903b4e6d4400902f1a45ada09006edd3ccc09029bb97b0e0901b359180009027b646c1a09012066fc0c0902e1d4ff4e09006410ef4009007cca57da09000eb115cc0903d7f8560e090134caf7000903e6ba571a09030d56330c09034e0ca84e09004709f2400901c8ef44da09023b31b6cc0901a50dc50e0902ff29260009012c74821a0901d943820c09027345f14e0903a106cd400903a4eaadda0901dbe08bcc09004b015c0e09018071cd0009011f0a8d1a0902b348d10c0901f7d1ca4e0903cfc6dc400900fd4f32da0900c23e04cc09036ea3430e0901ac58c000090193b0841a09017f36740c0900c4c4674e0903e31057400902472bafda09025a14adcc0902b3d20e0e0900b336ff000900c0795f1a0903491b3b0c0901c6ba204e09007ee65a400902dc659cda09034bbbdecc0900ea05ad0e0900a7ae6e000900c8610a1a0903476e8a0c0901e203194e0900ad41e54009016afb95da0903f231b3cc0902f9a1e40e0902b73c050009026e7d751a09038c96e90c0901fea1224e09013cf114400900e3871ada09009f327ccc0902ba3a3b0e0903f42e5800090332212c1a09027b4f3c0c0901c58dbf4e090348ca2f400903711697da090379fe55cc0902276a960e09009ae33700090305ee971a09031f26f30c09028950e84e0901c35732400901c6dc84da0902e236f6cc0903c821050e0902a77f66000902e3cf421a09013d20c20c09037a0fb14e090127b58d400900440b6dda090366b7cbcc09009bb51c0e09026a418d000903b816cd1a09015a9e910c09007a970a4e090321a21c40090151f372da09004bdf44cc0900c06a830e09007f2d80000900278e441a09032867b40c0902c7a6a74e0903b92997400902a93a6fda0903144e6dcc09039e2dce0e0902bf8bbf0009038baf1f1a090263dbfb0c0900159e604e09003d791a400900b1c55cda09027f671ecc0902c7976d0e09027770ae000903cc1cca1a0900e554ca0c0903f003594e09029fbe25400903a853d5da0903454373cc090161f5240e0903b56445000903caff351a09032e0c290c0901e1f9624e0902108754400903eb44dada0902f693bccc0900fa94fb0e0900f84e980009020cbfec1a0902d7af7c0c09020c837f4e090060826f40090129cdd7da0901681495cc0900fe26d60e0900af6b77000900b574d71a09029570b30c09025280284e090005d2724009000912c4da090241d436cc090095b2450e0901db51a600090140e8021a0900dd6a020c09000f41714e090387434d40090186b32dda09007a7f0bcc0902ed59dc0e0903afc24d000901ad1e0d1a09037265510c090014294a4e0902df965c4009029c5eb2da0901160484cc0902bcd7c30e0903e20c400009032722041a090331faf40c0903dba0e74e090055bed7400900848f2fda0903b3342dcc09020c0d8e0e0902be307f0009030537df1a09039420bb0c0901eee6a04e0903e562da4009038c271cda09026ffb5ecc09024eb72d0e0900c03dee000901dd1f8a1a090282650a0c0903c58d994e0902d3af65400902512d15da09017ec133cc09037821640e09034549850009020af7f51a09014567690c0901fd24a24e090250359440090025ca9ada0903a1b9fccc09015bc2bb0e0903e710d8000901a793ac1a0901496fbc0c0902d8ef3f4e09034987af4009026c4217da0900fc00d5cc09009f6f160e0900dfa3b70009026639171a0900140d730c09030f79684e09018275b240090336e604da0902cc1876cc0902914d850e090398dee600090218c6c21a09007c98420c09036576314e09014bdb0d4009016f99edda090248fd4bcc090052b89c0e0902836f0d000901d30f4d1a0903af2c110c09024c2e8a4e0900ce219c4009017a3bf2da090371e8c4cc09029b2b030e090000000000090⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 28 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 28 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 28 8 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 28 40 64 9 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 28 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 28 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (branch (a := 12) (p := 32)
              (branch (a := 12) (p := 64)
                (tape_leaf tape sound 28 12 128 11 (by decide) (by decide +kernel))
                (branch (a := 76) (p := 128)
                  (branch (a := 76) (p := 256)
                    (tape_leaf tape sound 28 76 512 17 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 28 332 512 17 (by decide) (by decide +kernel)))
                  (branch (a := 204) (p := 256)
                    (branch (a := 204) (p := 512)
                      (branch (a := 204) (p := 1024)
                        (tape_leaf tape sound 28 204 2048 19 (by decide) (by decide +kernel))
                        (branch (a := 1228) (p := 2048)
                          (tape_leaf tape sound 28 1228 4096 23 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 28 3276 4096 21 (by decide) (by decide +kernel))))
                      (branch (a := 716) (p := 1024)
                        (branch (a := 716) (p := 2048)
                          (tape_leaf tape sound 28 716 4096 23 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 28 2764 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 28 1740 2048 19 (by decide) (by decide +kernel))))
                    (branch (a := 460) (p := 512)
                      (branch (a := 460) (p := 1024)
                        (branch (a := 460) (p := 2048)
                          (branch (a := 460) (p := 4096)
                            (branch (a := 460) (p := 8192)
                              (tape_leaf tape sound 28 460 16384 25 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 28 8652 16384 26 (by decide) (by decide +kernel)))
                            (branch (a := 4556) (p := 8192)
                              (branch (a := 4556) (p := 16384)
                                (tape_leaf tape sound 28 4556 32768 28 (by decide) (by decide +kernel))
                                (tape_leaf tape sound 28 20940 32768 27 (by decide) (by decide +kernel)))
                              (tape_leaf tape sound 28 12748 16384 25 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 28 2508 4096 21 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 28 1484 2048 19 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 28 972 1024 18 (by decide) (by decide +kernel))))))
              (tape_leaf tape sound 28 44 64 7 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 28 28 32 5 (by decide) (by decide +kernel)))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (tape_leaf tape sound 28 2 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 28 18 32 5 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 28 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 28 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 28 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 28 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 28 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤28 ∧ gstep (tr (row n 36)) (cut n+d)=false :=
  finish (q := 36) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(28+1) = (36 : Nat) % 2^(28+1)) :
    ∃ d, d≤28 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x05
