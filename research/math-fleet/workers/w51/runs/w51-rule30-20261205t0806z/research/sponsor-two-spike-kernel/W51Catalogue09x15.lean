module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x15
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨33280, 28, 64, 0x27a6c7d2080003ad80b7bcf809675c1494703ced1462c0683f1819ac74400b7b7855eab805ac79d08730181cf4b48b283dd8c0ec9300063238f6c5f82db85846697038b1dbbd0b6826c2c0205940010df74a7fb811b8f9ea743031263dd000282e06714c70001d9e5e3334f836ecd0092c70025f909bb868176ac7b32c403206aee522b80bbf6d533f30395b8babe32809d644554b00377c7e1f1df8236fa697e17025c5df4bf36838df85b551400c22fbde77b80db24b0f6c3019cb121f38280a979349080034167a9abcf81671e2379470290ef29bc06831066e0374402c515db0eab827abefb9873023a9a33f8b283a001b01930037a981cdc5f83581bfe369703f9bcafe0b68179a4f65594036e491c77fb822d2997174300db3025700283e3b4bad70000aa7388e34f82dfac5002c702a352844b8682b8b45742c40000f1c0a22b823824ea03f3021323ae4e3282868a2464b00127c67d41df82273d5eee1702f9e9014f368045108225140232e4c0f77b83adac4da6c30262f45a63828000000020800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 15 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 15 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 15 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 15 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (tape_leaf tape sound 15 24 256 14 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 15 152 256 15 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 15 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 15 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 15 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 15 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 15 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 15 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 15 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 15 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 15 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 15 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤15 ∧ gstep (tr (row n 33280)) (cut n+d)=false :=
  finish (q := 33280) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (33280 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x15
