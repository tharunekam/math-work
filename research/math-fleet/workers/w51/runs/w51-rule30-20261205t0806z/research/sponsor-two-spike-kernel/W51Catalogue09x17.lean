module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x17
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨131584, 28, 64, 0x3189de580800363c8875bcf826a3541a94702cfc8500c06807a1b97a74402668652feab8363cd5e287302591772e8b28156abc4a930018f64eecc5f813e27510697008ddb8cf0b680406a2ee59402af5ad947fb8212a218c7430247d5cf200281cfba7ea7000020ef99d34f8143fd32b2c7021214371b8680a51d4c12c40289cbaeb22b804dc27853f30303c4f3de3282e5ec6cf4b0027bdbc551df82f992a21e170122d8eb9f36812ab97b351400f7760d877b80e418cd56c3013677771382831e87d9b0800078484e8bcf8170c21f1947012c17ec1c0681416719d7440296c32caeab80b68760387303119a1058b28059a74a7930030c45cffc5f803a5805d69700e830f140b680072cd53594013b1e7597fb81956173f74301d4195650028300a80f370001176551834f804d90a5a2c701c07356eb8682e3cb2d62c402064746422b834f112063f30347e02bae328333d70244b00274c99161df812561cc8e1701477f00ef36828028e64514023426ab177b8280864b86c30115c54383828000000080800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 17 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 17 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 17 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (tape_leaf tape sound 17 24 256 14 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 17 152 256 17 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 17 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 17 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 17 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 17 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 17 10 16 3 (by decide) (by decide +kernel)))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 131584)) (cut n+d)=false :=
  finish (q := 131584) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (131584 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x17
