module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x10
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1028, 28, 128, 0x2989832010103a1c0ef072080c840509e0a01055202420d803ea33e651502008ead2e948102336a304e02956b139e89826fd0b8a0c103988face5e0807218a9e5ca0301dd61304d80e3ef071b5500a2e6e561d480bc457e390e01d2b91dfe4982310cf7c6810365f15d1aa0832dac42508a03f0c216e88d8248d3ada19500cff82e6f1483680191cece021ad9579e09804729c3c04102d91cb9b160823a8410964a00f4bbf2d7cd8263e3d3bed5037ee340135480ba4136da8e0234f875f5c981248ad3d90100b20b3f3f20819e80dfc60a014f7ee5ba0d82f2c1715d150035b5a9369483b8827dd84e00d4030026898078846d78c101b1462bcde08135da462dca022ce565084d80e67ee3735501dcd69cf9d480e68f39110e02f2e002b64981fbc8e73e81002fa02f42a0838fc08b288a01b0bc0a808d8026d4eb499500b2c2f1471482fe6882f6ce037b4a87b6098309e9fe6841011986f9d960816076ab1e4a01e90f3b2fcd81aad5b4d6d502467717bb5481d20b2ea28e021a235dddc982af1fae2101025a6ae0272080cf7bf57e0a03ddb1e6a20d81948b23451500a7fe780e9482ef8cd6d04e0068ee567e898271d66b80c100c8877445e083432a6bc5ca01509358104d83323397bb55023a6d1481d48392d3b8990e01d08f3fde498376843d668101b23a5d3aa0839dbb80308a03051b4b488d835289424195035300e70f14819abbcaaece024477247e0983838be0a0410342b2ea516082f2a7dc364a009e598f37cd83bd1c609ed503bcd8fff35481acd3193a8e02878ec295c9827a7310790102398a409f20836c8b44a60a00ce49799a0d80a5f592fd15022532a256948044b08ff84e03ade4fe468982234f4558c1035e84626de0825e617b8dca02ab7969684d826f456bd35502bc153059d4801cae24f10e03c24cf21649800dc8d85e8100d2dd7ce2a083eccfe1488a01ca4491e08d83a5b7016995032dda37e71482efccb296ce0027d22cd6098211ae17484100eb051ab960812540583e4a006528654fcd83ca33bab6d5027674265b548257bf8d428e026a2a6abdc98000000001010⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 17 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 17 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 17 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 17 12 32 5 (by decide) (by decide +kernel))
            (branch (a := 28) (p := 32)
              (branch (a := 28) (p := 64)
                (branch (a := 28) (p := 128)
                  (branch (a := 28) (p := 256)
                    (tape_leaf tape sound 17 28 512 17 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 17 284 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 156 256 13 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 17 92 128 9 (by decide) (by decide +kernel)))
              (branch (a := 60) (p := 64)
                (tape_leaf tape sound 17 60 128 9 (by decide) (by decide +kernel))
                (branch (a := 124) (p := 128)
                  (branch (a := 124) (p := 256)
                    (tape_leaf tape sound 17 124 512 16 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 17 380 512 15 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 252 256 13 (by decide) (by decide +kernel))))))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (branch (a := 2) (p := 32)
              (branch (a := 2) (p := 64)
                (tape_leaf tape sound 17 2 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 66 128 9 (by decide) (by decide +kernel)))
              (branch (a := 34) (p := 64)
                (tape_leaf tape sound 17 34 128 9 (by decide) (by decide +kernel))
                (branch (a := 98) (p := 128)
                  (tape_leaf tape sound 17 98 256 13 (by decide) (by decide +kernel))
                  (branch (a := 226) (p := 256)
                    (tape_leaf tape sound 17 226 512 16 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 17 482 512 15 (by decide) (by decide +kernel))))))
            (tape_leaf tape sound 17 18 32 7 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 17 10 16 2 (by decide) (by decide +kernel)))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 1028)) (cut n+d)=false :=
  finish (q := 1028) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (1028 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x10
