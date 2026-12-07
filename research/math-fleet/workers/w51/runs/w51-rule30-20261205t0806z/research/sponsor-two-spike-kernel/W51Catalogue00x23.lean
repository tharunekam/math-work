module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x23
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8388609, 28, 256, 0x320d3a0000040a96a0f27c0400bc0b2e380419465824340419a64a6e2004117c42a95c0409c6bb67980415e82e0994041d90340d8004311e8af6fc0404983d08b8043f3d6c61b4042bf4dba0a00405b801b3dc0411d74a9e18042d2f82d4140400b81fcc0004294fc5067c040139980238042082d0083404204ad652200416e5f87d5c043ad34cab98042d7b968d940425fa3d71800438eb324afc041a7b0a7cb8042d7784edb40432acb714a0040dda56e7dc043dc8d88218040d7841f81404058eaae0000429b7f6927c0418a7c60e38041f3196c434042e3a5b8e20040be467c95c04095c61479804084fd629940433a0902d800439133796fc04131b95a8b80423b4e0c1b40437ae5640a0041a398f53dc041768bbfe180421521ab414042619cdac0004069314667c04307254a23804067aefa8340404fac9f2200423647add5c0439f4938b9804393613ad94041210899180042eaae6aafc040ac6409cb8042ac6f0cdb4042e462c74a004091df007dc0405493c6218042be0381814042f1d1bc00004271b7d327c0421308bee38042b585a64340403d1c7ae2004152a9e695c04191b9fa7980407f763c99404248b47cd80040573aa36fc0425f13dc8b804352355a1b404134a24e0a00417c731f3dc042159eade180433fcb294140426e87f0c00040e13a7c67c043fb4efc238040af4d0c8340413db109220040927efbd5c043eb3f76b98040777b54d940414a81931800432416e0afc042825c13cb8040da826adb4041bd12dd4a00404d84727dc0413a05442180436bce4b8140402f0332000042c4bbf527c0430497bce380433bbbb84340406b8634e2004248bdc095c0401e25b8798042d5237e994042b3cd9ed800431944c56fc0413cbf068b80438aea801b4041a484400a00413535113dc04174898be1804050397f414040159986c000423fbeaa67c043b018c6238040dfcab683404177e1732200405b6691d5c042747634b980429bc426d9404393e6fd180041d6db0eafc0433ade4dcb8042d143b8db40421821fb4a004273e87c7dc0409e5a8a218041ef5fe5814043c260300000432db65f27c04253d322e38042a897724340420f8e76e200414261da95c042ffc186798042f3fd309940431e63d0d8004313c01f6fc042b11c608b804180f9161b404237d82a0a004132e8cb3dc041ec8f59e18040e2297d4140412101ecc0004371046067c042287850238040d7bd5083404315ec5522004142ae77d5c042e3f45ab980408a4038d94041bdbd47180043e7c4d4afc04052bf37cb8042f74bdedb40418965e14a00428901de7dc040ac595821804152358f8140407c501e000040002af927c04088d3f0e38040005b3c43404382df48e2004067a2ac95c04190e3447980408702f2994042cfd872d800402445296fc041ae1e4a8b8043020e3c1b404104df340a00439099253dc04131b3cfe1804046e17b414041af4bcac00043e7891667c042979fba2380419b686a8340413a5fcf220040ce37bdd5c043ed7088b98042e5c10ad94040e2204918004152f87aafc0439a0d79cb80401a4dbcdb4042e4a9b74a00439ff1707dc0437c8ed6218042cef491814043c78d4c0000413ef0a327c04283ac6ee380402052b643404280c4eae20042f0e99695c040aca46a7980419354ec994043af3decd800431549736fc041b2904c8b804175864a1b40401444de0a00434eebcf3dc04181753de180410ab919414041d56cc0c00042b6d6ec67c04142594c238042ed77bc834041c26059220043eae18bd5c04385c1a6b980406a1c64d94042f70da3180041d64db0afc0419d0e03cb80434aaf3adb4043bd362d4a00406441227dc0437f13b4218041745a7b814041290fc2000040226b2527c0406bf94ce380434f2da8434043046ea4e2004236a17095c041f6d5e87980407dfe0e994041aea0ced800421c9a556fc0419474168b804363c9901b4042b664300a00428204613dc040b332fbe18040b1902f414041e2dcd6c000423f2c3a67c0400d3036238040ec042683404058e9a32200430f7ce1d5c043319424b980435dfcd6d94041f86cad1800410a9e9eafc040d593ddcb8040648268db404303df8b4a0043e573cc7dc040c37a9a218041e06df581404000002000004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 24 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 24 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 24 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 24 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 24 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 24 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 24 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 24 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 24 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 24 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (branch (a := 7) (p := 64)
                (tape_leaf tape sound 24 7 128 16 (by decide) (by decide +kernel))
                (branch (a := 71) (p := 128)
                  (branch (a := 71) (p := 256)
                    (branch (a := 71) (p := 512)
                      (tape_leaf tape sound 24 71 1024 22 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 583 1024 24 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 24 327 512 20 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 24 199 256 19 (by decide) (by decide +kernel))))
              (branch (a := 39) (p := 64)
                (tape_leaf tape sound 24 39 128 16 (by decide) (by decide +kernel))
                (branch (a := 103) (p := 128)
                  (branch (a := 103) (p := 256)
                    (branch (a := 103) (p := 512)
                      (tape_leaf tape sound 24 103 1024 24 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 615 1024 22 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 24 359 512 20 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 24 231 256 19 (by decide) (by decide +kernel)))))
            (branch (a := 23) (p := 32)
              (branch (a := 23) (p := 64)
                (tape_leaf tape sound 24 23 128 16 (by decide) (by decide +kernel))
                (tape_leaf tape sound 24 87 128 18 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 24 55 64 13 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 24 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤24 ∧ gstep (tr (row n 8388609)) (cut n+d)=false :=
  finish (q := 8388609) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(24+1) = (8388609 : Nat) % 2^(24+1)) :
    ∃ d, d≤24 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x23
