module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨66048, 28, 64, 0x1dcdac84080013455a01bcf82059bcae947017f474acc068078a0efe744029de97c3eab8210e2da68730210a74ea8b283791304e93002a73b7c0c5f8156531ec69702dc15edb0b681da014fa59403e7a34607fb833b6499874301d1ecfe60028035e1da6700023f3f06134f81d6b6d1f2c702f3b938db8680dc798cd2c401e6a1f8722b8148534c93f300bf82a89e3280d14a8234b002bc51be11df83facfcdde170246ee055f3680461fcf751403ec800fc77b83c82be696c3035230e1d382823bd423f0800243b610cbcf82117fca594703675f05dc06834017dd17440151ab346eab80e7fe6e78730371391318b2833eec52b9300195f5753c5f81f869b4169702a4fdfd80b6809e9d0bf5940087f0afd7fb823e11a3b743027bb703100280d55f3a770001c28ef3c34f81aa927fe2c70111988f2b8683db6fd2a2c40008cc97022b829e789a23f3012bdab7ee328123d4f604b003ac3f9521df807d0bb94e17001e1f492f3681c789ff0514014234eed77b82cb84d746c3033e4ee7c3828000000040800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 19 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 19 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 19 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 19 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (tape_leaf tape sound 19 24 256 14 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 19 152 256 19 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 19 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 19 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 19 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 19 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 19 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 19 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 19 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤19 ∧ gstep (tr (row n 66048)) (cut n+d)=false :=
  finish (q := 66048) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (66048 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x16
