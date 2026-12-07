module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨2049, 28, 64, 0x3a7c000200432e9796b5c043db26745980420bf6a5b9404368a00ab80041f90f1d0fc04080e071ab8041b3e4a23b4040ce33b12a0043a6abdb1dc0426d75a0018042180d66a14041f1e4dca00043f88c2f87c0425d40f60380409c8eb723404164f6fe020043219274b5c04297acd65980426516a7b9404160d180b80040aa5a970fc043b4fa13ab80438c61203b4042f500a72a00438ec94d1dc0420991e20180425bb8c8a1404106917ea0004101743187c043acf85c038040039601234041f8e7500200418dcd86b5c0422ab884598043c4d915b94043b6bb7ab800427a0f0d0fc0402e3d81ab8043ea37323b40438f9da12a0042d14d4b1dc0422e7c500180421ed1b6a14041ad946ca00043514b1f87c040019c26038042b67287234041983e8e020043ee3464b5c041ff6326598042ccfd57b94040405810b8004331bd270fc0415d4ca3ab8043f67cb03b404250f9972a0041fc443d1dc0438a9ad2018043c2b998a14041eb502ea0004221448187c0402bdf4c0380411d0b3123404000000002004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 23 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 23 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 23 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 23 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 23 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 23 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 23 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 23 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (tape_leaf tape sound 23 7 64 13 (by decide) (by decide +kernel))
              (branch (a := 39) (p := 64)
                (branch (a := 39) (p := 128)
                  (tape_leaf tape sound 23 39 256 22 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 23 167 256 23 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 23 103 128 21 (by decide) (by decide +kernel))))
            (branch (a := 23) (p := 32)
              (tape_leaf tape sound 23 23 64 16 (by decide) (by decide +kernel))
              (tape_leaf tape sound 23 55 64 15 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 23 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤23 ∧ gstep (tr (row n 2049)) (cut n+d)=false :=
  finish (q := 2049) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(23+1) = (2049 : Nat) % 2^(23+1)) :
    ∃ d, d≤23 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x11
