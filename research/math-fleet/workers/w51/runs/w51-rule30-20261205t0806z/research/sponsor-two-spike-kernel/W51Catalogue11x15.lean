module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue11x15
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨34816, 28, 128, 0x3a11dd46200036d0dfd304f833f8d303fc70370f1dbf68681e93d15bfc4027eb3de0f2b8025681616f30143761f2732813753314fb001743af4c8df815eed1e6b170164208fa6368297b1e6e61401567427fc7b8048d42c51c301e37e09688281ec08eceb80037ec95d82cf80543ddace47028643f2e30680abd5538c440038c3776dab8188617b9f7300d78559ffb281b8ebafe430013301b53b5f82e9efcc0d97014f656bc7b68264a3b59c9403679ff0eefb83fdc688424301c567698102835cd463c60000dd4a60b44f823b971f83c700f829e312868175ff325bc4001ef9083b2b806174509af3039403fabb32800ef55423b0008d2e425cdf823e45b36717000b389ffa368175371ec2140384a40f587b836c5c8f25c300acf292cc8283686d4faf80001469ccd6cf818258e402470206ad286f0680861bad704402b842da51ab835fab7d3373009deed663b280fdb90a90300316df472f5f838463f269970302b3270bb681857133889402534b7a0afb839a762f4643010c50a3150283b54b05fa00009bbe5e184f83228ecb57c702c479762e8682dcf7e5d7c403c56902072b81e6f4047ef301912974bf328117948777b000c1995330df8299e1e5331703c007ec9e36833160d46e1402bd5af2147b836e09ae39c302845ed110828220ff39038001cb9b5fdacf81ffee88364702bb3a9eab068209e779544402ae4f5195ab80feb1ab9773034e393737b2803dcd256c3000875d24635f83283ee5159700e042237fb68394e1b2d49401b4f72976fb83f59d0eba4303b394e6390281bc03406e0001460ad9cc4f83acf65d3bc70183213e5a86836146c343c402b1e511832b80361abac2f30054fb54133280e1b22f0bb003bd5b08d4df8026a8414f170091e84ed23683390cc19a1400a99885c07b83701b519dc30383caa3648283a580bb778003e133661ecf81c0f8890a47020f8a5f1706802cb12cf84401f648d779ab810772c02b7303e2607dfbb2809e9b86e83000f75c1ee75f8112e43f2197014d24f9e3b683b82d013094039d6140c2fb822311de2e4301a26c02dd028000000022000⟩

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
                (tape_leaf tape sound 15 8 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 72 128 11 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 15 40 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 15 104 128 11 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 15 24 128 9 (by decide) (by decide +kernel))
                (branch (a := 88) (p := 128)
                  (branch (a := 88) (p := 256)
                    (tape_leaf tape sound 15 88 512 15 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 15 344 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 15 216 256 12 (by decide) (by decide +kernel))))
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
    ∃ d, d≤15 ∧ gstep (tr (row n 34816)) (cut n+d)=false :=
  finish (q := 34816) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(15+1) = (34816 : Nat) % 2^(15+1)) :
    ∃ d, d≤15 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue11x15
