module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x13
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨8704, 28, 32, 0xd1df34388000547ff383cf82fd88864147038f30cd140680bd9e237f44035680f366ab82359595a0730000533560b28288dd10b13001257371045f80aa62a68e970185d41af8b681e424bb0d94007da8378ffb837753247f4301213738180282e01864df00020724f03b4f8027acd77ac702ece2444386805726df5ac400b6e52b2a2b83781c023bf300112d01f632819970dfdcb0025063dd49df8212e313a617004fc4f1a73681f664ca4d1402b37cf1df7b81e28570aec302698c38bb828000000008800⟩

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
                (tape_leaf tape sound 13 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 13 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 13 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 13 24 128 13 (by decide) (by decide +kernel))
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
    ∃ d, d≤13 ∧ gstep (tr (row n 8704)) (cut n+d)=false :=
  finish (q := 8704) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (8704 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x13
