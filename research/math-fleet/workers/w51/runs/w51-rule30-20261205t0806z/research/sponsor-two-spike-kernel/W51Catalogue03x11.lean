module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue03x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2056, 28, 64, 0x2e5d47fc20200d89828b6158020ded05afd009b9b24421c82c9e24f76f603a967335a61811ec8ef0f190083340345588190fca0d5e2028ed586e3b582050a6bd49d01cee015ac3c83844671a99602d55b542b018190259e0b7903f97b8161f883b3da66de020163c21bca15812dc33d66fd0328fe0d261c831aec7dc2f60022d87a766181d3faa52b1902bd70f7715881ae931b59e200a947aadfb58161e1ab589d03528517783c818a286825960070f7eeef01820885d8a779009925212df881d8528bba020230d33fae15804a62c012fd004b1c53fa1c82dc5a23cef6020f1f38b2618284fc0f57190355c3c3fd58816cfa8cede200f43f6f9bb580cd9cf16c9d026d99ad743c83737765a19600d4678b8301811d1282737902de8bfe19f88037b743f6020228d65b421583c3dc5a7efd013b88c4ee1c8185040acaf6031d6ddf6e61808c324c631903eedeebf95881cf610951e2022b55ac57b581fff040309d034f3d60703c8258c7cd7d96011769e2370181bf9852cf7900d455af25f88000000002020⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 15 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (branch (a := 0) (p := 16)
            (tape_leaf tape sound 15 0 32 4 (by decide) (by decide +kernel))
            (branch (a := 16) (p := 32)
              (tape_leaf tape sound 15 16 64 7 (by decide) (by decide +kernel))
              (branch (a := 48) (p := 64)
                (tape_leaf tape sound 15 48 128 12 (by decide) (by decide +kernel))
                (branch (a := 112) (p := 128)
                  (tape_leaf tape sound 15 112 256 13 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 15 240 256 15 (by decide) (by decide +kernel))))))
          (tape_leaf tape sound 15 8 16 3 (by decide) (by decide +kernel)))
        (branch (a := 4) (p := 8)
          (branch (a := 4) (p := 16)
            (tape_leaf tape sound 15 4 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 15 20 32 6 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 15 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 15 2 16 2 (by decide) (by decide +kernel))
          (branch (a := 10) (p := 16)
            (tape_leaf tape sound 15 10 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 15 26 32 5 (by decide) (by decide +kernel))))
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
    ∃ d, d≤15 ∧ gstep (tr (row n 2056)) (cut n+d)=false :=
  finish (q := 2056) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (2056 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue03x11
