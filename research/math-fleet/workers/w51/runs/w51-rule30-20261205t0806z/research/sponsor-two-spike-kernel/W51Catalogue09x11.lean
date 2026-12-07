module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2560, 28, 32, 0x13c1ab1d28003e13566f1cf838b6c3b4f4700413d8dee0683dc1a7da944024e6c1754ab80d36e01627300a5d0913eb282fd372a2330010fee712e5f81d2e9feac9702206fb60ab682f3480023940218d33795fb824cf0a08d4303c3ac05460280d7cd638d00024a2061bd4f83fb147cc8c701d77cc26986823cd76570c400617931f82b81d02d60d1f301ccd954c03280643103bab001db1aff67df8056a2d8c41700afb118d536836cddf54f14021171069d7b837787ab14c301b199d319828000000002800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 13 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 13 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 13 8 128 13 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 13 40 128 13 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 13 24 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 13 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 13 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 13 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 13 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 13 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 13 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 13 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 13 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 13 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 13 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤13 ∧ gstep (tr (row n 2560)) (cut n+d)=false :=
  finish (q := 2560) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (2560 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x11
