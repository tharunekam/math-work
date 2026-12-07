module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue02x07
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨132, 28, 64, 0x21e1c115021026388552d8080029afb6d2a00b4cad5bbad80c420f7be750181e12a8774814fe352dc2e0060f14e622980c261b162610367a74a2dc082d120adae6a02820734896d810d746590b5024c784d21b480b2fd5a51ee030f83576e6983068929e7a10170abd5a70083d45f5b48aa033ac39f4b2d8037b70f57f501b2fe9301f4831d0a95a7ae0326f1865ea9806fc37a6ee1038d46cb004080cf4c9bf2ea03ce5a80e4ed815c5fe286350331efda143480978731736e02c484ac07e981e767bfc2210247f238db8081b29954232a02a0a54565ad810220fde07500e01df9217483447b94562e03903ba5d02980b1d6afa46100aef5d6dfc0819be74cc46a0294e5fec36d82cfd87afeb50265016d47b48102c3d253ee01b15d5c4c69833c8e6f01a1005d933c4900810ad76622aa037a752fcd2d8397406aa5f500f2ff2a6ff4824396b2c9ae00fd0ff854a980d0d223f8e100f3ce081e4080f9825018ea00441f7022ed83e53b2d4835039a26c06e3480e85679f96e03cea74aa9e98000000000210⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 12 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 12 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (tape_leaf tape sound 12 8 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 12 24 32 4 (by decide) (by decide +kernel))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 12 4 16 2 (by decide) (by decide +kernel))
          (branch (a := 12) (p := 16)
            (tape_leaf tape sound 12 12 32 5 (by decide) (by decide +kernel))
            (tape_leaf tape sound 12 28 32 7 (by decide) (by decide +kernel)))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (branch (a := 2) (p := 16)
            (tape_leaf tape sound 12 2 32 7 (by decide) (by decide +kernel))
            (branch (a := 18) (p := 32)
              (branch (a := 18) (p := 64)
                (tape_leaf tape sound 12 18 128 9 (by decide) (by decide +kernel))
                (branch (a := 82) (p := 128)
                  (tape_leaf tape sound 12 82 256 11 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 12 210 256 12 (by decide) (by decide +kernel))))
              (branch (a := 50) (p := 64)
                (tape_leaf tape sound 12 50 128 10 (by decide) (by decide +kernel))
                (tape_leaf tape sound 12 114 128 9 (by decide) (by decide +kernel)))))
          (tape_leaf tape sound 12 10 16 2 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 12 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 12 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 12 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 12 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 12 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤12 ∧ gstep (tr (row n 132)) (cut n+d)=false :=
  finish (q := 132) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(12+1) = (132 : Nat) % 2^(12+1)) :
    ∃ d, d≤12 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue02x07
