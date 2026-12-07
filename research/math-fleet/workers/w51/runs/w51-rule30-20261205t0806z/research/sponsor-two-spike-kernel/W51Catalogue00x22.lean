module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x22
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨4194305, 28, 256, 0x6a6810000041e8ffbf27c042378f42e38043ec5a12434040a35396e20040feb63a95c041635066798042851590994042b71330d800435c6f7f6fc0401f8a808b80422562361b4043f5464a0a00430cf06b3dc043e42979e180437f721d4140400c790cc0004383dc4067c042ffd2702380424d3b708340427049f5220043d31f17d5c040da963ab980429a3818d940425468271800419701b4afc041dd9857cb80418a813edb404288f0814a00408b3e3e7dc042956378218040a9b0af8140430b92be000042cc1b9927c043a69dd0e380400f681c434043c72b68e20041d872cc95c04018e9a47980416cb65299404333f4d2d80043bd04c96fc040c9e4aa8b8041506e1c1b40402235140a00408f1cc53dc042890c6fe18041b191db414043884a2ac0004362123667c0400ed31a23804238f78a8340428926ef220042d50d9dd5c04209a728b980411c686ad940412e252918004263e29aafc0415c6519cb8040d7b29cdb40413c8fd74a0042347f107dc040024736218040384cb1814042dba86c000040d2dac327c040b8284ee38043b5369643404035b50ae2004171caf695c04377020a79804059db8c994041ee7eccd800438e8d136fc04112182c8b8043e412aa1b4042ce06be0a0041da856f3dc0426ae01de18041d4c3b941404177e960c0004165f8cc67c043a9c6ac238040d25ddc8340419927b92200412a7dabd5c041983886b9804191d804d94042e3f2431800422c0090afc0402ca323cb804279015adb4043d802cd4a004043d2027dc042da4d94218042d1af1b814041c8752200004193878527c043585face380406e63c8434043cf9684e20042a4929095c041826948798042a4c6ee994040771c6ed80042721e756fc040e48bf68b80400fd4701b40417bbd500a00402712013dc04233c0dbe1804048698f4140429c7736c00040211b9a67c04321ea562380410f83c68340400b1b83220041bd0741d5c041c63644b980408325b6d94040abf3cd180042f4187eafc04302847dcb804116e888db404140782b4a0042d4b1ec7dc040c72b3a218041a84695814040de44000000423b266f27c04010ec52e3804034b9e2434042b67b46e20042ad84ca95c0412caf567980427a55c099404170a4a0d8004221294f6fc043df48308b80416a69e61b404095745a0a00432060bb3dc040355b89e1804136a9cd414041f7d51cc000423498f067c043ad8b202380415a6220834043a860452200436bff67d5c0421831aab98040057148d94041a9bdb7180042e7a944afc042abf4c7cb804381bfaedb4043d265914a00406bb48e7dc04367f528218040d94abf814041ee188e0000439caf0927c042f3aec0e38042c511cc434043a42918e20042a6b59c95c041f29d747980435cb0c29940439d0722d80043d4b9996fc041c14bba8b804171f72c1b4041be8ac40a0043b734153dc042bfa99fe18042203f8b4140417ce03ac000404078e667c0420b0eea2380429a941a834041509dbf2200400c780dd5c043fa0a18b9804260715ad94043246bf918004240e90aafc043bed3e9cb80416d6cacdb40419282a74a0041f627e07dc0417e3ca621804006e3a1814041f14b1c00004285a5b327c0409bbd9ee380429a4706434041a7fd9ae2004032140695c041859c9a798043b2515c994041c8f95cd8004317c6436fc0436e75bc8b8042c537ba1b4043d6f22e0a0040a15e3f3dc04258518de180428ead89414040bc0a50c00041135bdc67c04160719c238043c127ec834042208b69220040c6ed5bd5c041166a56b9804341c634d94041851d7318004334d9c0afc041e8ae33cb8040e01b0adb4041ce66bd4a0040de1e527dc041853ae421804139472b8140410f2f52000042609ad527c0423b9bdce380415abbd843404202f014e200411c51a095c041a39d187980412b951e994043991fbed8004039f4656fc04191e0668b8041988be01b4043df20a00a0041b62bf13dc04325532be180409642df4140410d7366c0004046838a67c040886726238041440056834041f85053220043f07cb1d5c042ffd9d4b980425ba3c6d94040f0a79d1800435f12eeafc04065feedcb8042b535d8db40431a90db4a004214eadc7dc0438ece2a21804024610581404000001000004⟩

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
                      (tape_leaf tape sound 24 71 1024 24 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 583 1024 22 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 24 327 512 20 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 24 199 256 19 (by decide) (by decide +kernel))))
              (branch (a := 39) (p := 64)
                (tape_leaf tape sound 24 39 128 16 (by decide) (by decide +kernel))
                (branch (a := 103) (p := 128)
                  (branch (a := 103) (p := 256)
                    (branch (a := 103) (p := 512)
                      (tape_leaf tape sound 24 103 1024 22 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 615 1024 24 (by decide) (by decide +kernel)))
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
    ∃ d, d≤24 ∧ gstep (tr (row n 4194305)) (cut n+d)=false :=
  finish (q := 4194305) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(24+1) = (4194305 : Nat) % 2^(24+1)) :
    ∃ d, d≤24 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x22
