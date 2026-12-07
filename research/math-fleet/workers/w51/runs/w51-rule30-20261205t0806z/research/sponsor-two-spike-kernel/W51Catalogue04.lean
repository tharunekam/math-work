module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨16, 28, 64, 0x874f8000401de5d2f2d6b83efb64ce8b3001c17ed4b728066d14015700023f21e3a1f805101c0e357036367c9447683599c67625403af4d57b63b8124daeb400303b4301acd42804be3c9b940032ff1185f0f826cba81ec0700f1391d6e4680f2c9edfc0400464324e96b804d2f59acb3037cca2d4f72813ac1a30170037154b52e1f82c769f42757022718c240768075ea014e5403971d929a3b83841323c403018cb771914280420d22fd40013a02e8630f831759f0b8070088072c0246833bf1cea00400931b9b0d6b8194557108b3036f89b22b7283576d76f570021cf41e1a1f81d85c7b03570107d46e647680071f3b42540395a29a963b82c45cf8a003024c3da36d4280635b28d940023ea2963f0f834803384c0702fd6ce50e468083307d1c0401dfdc68c96b82e3fec64cb303f599faaf7280e080b0217003b6637a4e1f839aba9947570217ecf960768324a1f32e540173f8887a3b81471535a40300ff85733142801bd6a05d4001144289030f829857be9807007a3a1662468000000000040⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 16 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 16 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 16 8 64 6 (by decide) (by decide +kernel))
              (branch (a := 40) (p := 64)
                (branch (a := 40) (p := 128)
                  (tape_leaf tape sound 16 40 256 15 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 16 168 256 16 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 16 104 128 14 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 16 24 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 16 56 64 8 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 16 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 16 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 16 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 16 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 16 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 16 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 16 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 16 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 16 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤16 ∧ gstep (tr (row n 16)) (cut n+d)=false :=
  finish (q := 16) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(16+1) = (16 : Nat) % 2^(16+1)) :
    ∃ d, d≤16 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04
