module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x07
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨144, 28, 16, 0x1f07882262403f2150117cb801ae6b7da930275d58c0d1283e73e9db950010f5782457f80619db376b701fc4467add6832eba6c39b40392e31e4ddb8208681b756302d5cb8576e280b0339d6520019a66ba5baf80b71a39bba702d3f7ccfda68000000000240⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 7 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 7 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (tape_leaf tape sound 7 8 64 6 (by decide) (by decide +kernel))
              (tape_leaf tape sound 7 40 64 7 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 7 24 64 7 (by decide) (by decide +kernel))
              (tape_leaf tape sound 7 56 64 7 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 7 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 7 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 7 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 7 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 7 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 7 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 7 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 7 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤7 ∧ gstep (tr (row n 144)) (cut n+d)=false :=
  finish (q := 144) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(7+1) = (144 : Nat) % 2^(7+1)) :
    ∃ d, d≤7 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x07
