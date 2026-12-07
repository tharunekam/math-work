module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue04x15
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨32784, 28, 64, 0x1fad2d92004013a09b28d6b82edd2b988b302fba61aab7283be4336757001ab08c89a1f82315de483570306d344e476824b10efc25400afd5f2163b83ec6e5f2003031f1a74ed428020b03b5940011c209cbf0f8008f910cc070021fdae8e4682f37d2a9c0400f18d87496b816d0e58ccb303d11fdc2f7280247a55a17001a9844fce1f80616b01c757003d45f3e07683460754ae540285ba45fa3b8304fb1e240303287dabb14282160c43dd40031c59d0830f83a3aedc180700cc88c5e246804ded34800400813e16ad6b8363b1e668b301cc8f41cb7281392bad9570002f2eeeba1f8253b5e063570143e233c47681237da7e254007c1caa363b836f8eeec0030116ab954d4280d0590c39400034bac9df0f837bf8f66c0701182fc1ee4682ea1b157c04021909f5696b80cdbc512cb3016147c5cf7281d9d91f817001c74c60ae1f81a29267a757008253b1c076812f81e2ce54027adb7a1a3b833e97d3440301fc240f114281f0b4417d400102ed8ce30f83f0f69b380701d5ef7a82468000000020040⟩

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
                  (tape_leaf tape sound 16 40 256 16 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 16 168 256 15 (by decide) (by decide +kernel)))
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
    ∃ d, d≤16 ∧ gstep (tr (row n 32784)) (cut n+d)=false :=
  finish (q := 32784) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(16+1) = (32784 : Nat) % 2^(16+1)) :
    ∃ d, d≤16 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue04x15
