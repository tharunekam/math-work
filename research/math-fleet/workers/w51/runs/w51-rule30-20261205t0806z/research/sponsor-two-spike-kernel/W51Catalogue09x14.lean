module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x14
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨16896, 28, 64, 0x18d491108001371b5d2bcf83e4e58ff947005846e33c06807cd37cb74401b31bc18eab822b6b5b187303d7c2d578b282db501e9930023947795c5f81aa81c2b69700cb64d560b6821cdd74d5940213a7b8f7fb80c86630974301ea9988f00282b4100a570000641e4d634f8324a84e82c7020e61dccb8680c8d906c2c4034f2b75222b8227266c83f300d07fe6ce3281147ccce4b001e80cbac1df825bcaf66e1701501588cf36838e9ef0a51401fd399e777b8017482826c302e33d32e382806703f2a0800214e106fbcf8183ec9ac9470327e4aaac0680636d55474401154b97deab80439b5b887302ebf24bc8b28255eaca493003727541ec5f830bf43ee697012a3a4d50b6824e381c859403ce80fc27fb81f3cab2274301ed917e800282f4197f470002252246b34f81f4f54b12c703e5be6f3b868015a95eb2c403209931d22b81a40651b3f3012da6de3e3282cd899cd4b002af4d2471df83c59373fe17031c81813f3680a112c3d51400f7752d677b830ae38476c30351be8273828000000010800⟩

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
                  (tape_leaf tape sound 15 24 256 15 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 15 152 256 14 (by decide) (by decide +kernel)))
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
    ∃ d, d≤15 ∧ gstep (tr (row n 16896)) (cut n+d)=false :=
  finish (q := 16896) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (16896 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x14
