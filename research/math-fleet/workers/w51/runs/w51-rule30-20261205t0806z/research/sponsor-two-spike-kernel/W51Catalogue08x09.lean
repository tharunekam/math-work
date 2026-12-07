module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue08x09
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨768, 28, 64, 0x1e0e99d50c000c27245c78f83f87ee915870021248fc9c682185fba0d8402cf296a07eb83dd3eb7bf3300e54199b5f282ae0ca072f0027cb0e51d9f82226ae59fd7007e451a37f68063f792f0d403abba22aabb8060215a57830067c59086c280a8f8384ac003b1b47a998f829293c4338701ac24ae1fc6839aa7067784014aefb045eb80b6ecd66133017e1aba1bf281d9962050f001cc586cb79f81a03b3ec5d7031dc1b035f6839b35cbf2d4003864940cbb816d40ede58303e13e9b5cc283a4caeb6cc0002d42afcb8f8028875c4187010000f6cdc683695b7e418403c546cfb3eb82cc3d8f6333036a8ac539f280fd1af19ef001a07e66419f814410b22bd701c165c2b3f681ebbde5ccd4003d71998ebb83318ea5438303978d7b7ac28336f4f83ec0016aa7b66d8f818b07500f87021bab2d63c680d561c87384015af7bf09eb819fc931b533013b003abff283e41286f4f00084e3a6539f83fcf7d809d703f18b7f69f680b2904396d403051f98a0bb8273c60f4983036c666db8c28000000000c00⟩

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
                (branch (a := 8) (p := 128)
                  (tape_leaf tape sound 13 8 256 13 (by decide) (by decide +kernel))
                  (tape_leaf tape sound 13 136 256 13 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 13 72 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 13 40 64 8 (by decide) (by decide +kernel)))
            (branch (a := 24) (p := 32)
              (tape_leaf tape sound 13 24 64 9 (by decide) (by decide +kernel))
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
    ∃ d, d≤13 ∧ gstep (tr (row n 768)) (cut n+d)=false :=
  finish (q := 768) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(13+1) = (768 : Nat) % 2^(13+1)) :
    ∃ d, d≤13 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue08x09
