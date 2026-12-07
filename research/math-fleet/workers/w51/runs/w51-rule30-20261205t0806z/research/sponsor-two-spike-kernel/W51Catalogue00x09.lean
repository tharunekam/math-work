module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x09
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨513, 28, 32, 0x2cc9d7a008040d17eb9104043128cf085004205461786c0436b97d70a8042e77398ca4041676ee4a70041177cabc4c043962dc6e08042cec80c70404305e2e7650040ccf5f6a6c040a2a1ba2a804101415f6a40426828ef070043029eb8a4c043963a87c0804038f947d040428c656dc5004196d276c6c040fd6ab74a8041a1176c0a4043bdb61fe70042d11ecd84c043767274a08040d37b82304043e10e10a5004268a5b366c043443d74ea80413b72082a4041410104c700434201df64c04000000000804⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 18 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 18 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 18 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 18 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 18 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (branch (a := 1) (p := 16)
            (branch (a := 1) (p := 32)
              (branch (a := 1) (p := 64)
                (tape_leaf tape sound 18 1 128 18 (by decide) (by decide +kernel))
                (tape_leaf tape sound 18 65 128 16 (by decide) (by decide +kernel)))
              (branch (a := 33) (p := 64)
                (tape_leaf tape sound 18 33 128 16 (by decide) (by decide +kernel))
                (tape_leaf tape sound 18 97 128 18 (by decide) (by decide +kernel))))
            (tape_leaf tape sound 18 17 32 14 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 18 9 16 9 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 18 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 18 3 16 9 (by decide) (by decide +kernel))
          (branch (a := 11) (p := 16)
            (tape_leaf tape sound 18 11 32 12 (by decide) (by decide +kernel))
            (branch (a := 27) (p := 32)
              (branch (a := 27) (p := 64)
                (tape_leaf tape sound 18 27 128 17 (by decide) (by decide +kernel))
                (tape_leaf tape sound 18 91 128 16 (by decide) (by decide +kernel)))
              (branch (a := 59) (p := 64)
                (tape_leaf tape sound 18 59 128 16 (by decide) (by decide +kernel))
                (tape_leaf tape sound 18 123 128 18 (by decide) (by decide +kernel))))))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (tape_leaf tape sound 18 7 32 12 (by decide) (by decide +kernel))
            (tape_leaf tape sound 18 23 32 11 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 18 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤18 ∧ gstep (tr (row n 513)) (cut n+d)=false :=
  finish (q := 513) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(18+1) = (513 : Nat) % 2^(18+1)) :
    ∃ d, d≤18 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x09
