module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue11x14
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨18432, 28, 128, 0xb5d848120003520af7404f82a7c0442fc70163cbfb268681b4a4abafc401cb078c1f2b821be64766f3013b53377732833e662edfb001def0c8b8df83fa35841b17010259d296368149222c3614025e7d596c7b830de04341c3000ee680988283ad80193b8002145b8932cf807e2c247e47030531f7f306803063543c4401ca07a63dab83e655b2cf7300c522954fb282c1b646f430029d66fdeb5f82bd25741d970181bd2ad7b6833a285c8c940314c72f9efb82be26d4724300f09818b10282037251960003fbceec444f82091a7cb3c7009526cc8286815307eecbc403d108318b2b800b0835caf302b20a556b3283f2386193b002c2b43eacdf8103e9dc3717014442e08a36821da2c8d21402586098287b814a29bdf5c302bb4365bc828021eb575f8000618adae6cf819434d53247004ef664ff0682f5a2f64044037cca8b61ab80709ca0e3730331134af3b283bd62a3403001deb6965f5f8253110b39970027c72a7bb683740322b894020943b4fafb82429b02d64301ecc8416502826137614a0001f32460684f82d5f8aac7c7005d8cd13e868279907d07c402e7758d972b8173d9000ef302e738f3ef3282b90f25e7b002b2d96640df8135cc90c317030e7e69ae3682a1b5af3e1400eb973a047b815be25969c3011b9a456082804f0276538000414124aacf83c2c65806470309c72f7b06824bc9776444006b444d45ab8386af95c77300445a4307b282f706067c30010bdcaeb35f81971f9545970063ef26afb68242096b449400055c6c06fb80eedb414a43036989c009028104e0973e00039e0a573c4f82ce964d4bc7035054340a8682c82a8053c4025ff217732b80468aea52f30002900dc33281d72e4fbbb0033121e524df82c3fbb09f170203cada2236812c2468ca140268d6f8707b811795f18dc30366bc16d48283bce34a878000a5fa726ecf816286ca7a4703cd486e47068006557988440327e94809ab804e7446fb73007f4fbfebb281274412f830019e431b575f813db9aa719703f3d3d993b6830708f20094033c35c772fb8283c0c2fe4300c504c4ad028000000012000⟩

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
                (tape_leaf tape sound 17 8 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 72 128 11 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 104 128 11 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 17 24 128 9 (by decide) (by decide +kernel))
                (branch (a := 88) (p := 128)
                  (branch (a := 88) (p := 256)
                    (tape_leaf tape sound 17 88 512 17 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 17 344 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 17 216 256 12 (by decide) (by decide +kernel))))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 18432)) (cut n+d)=false :=
  finish (q := 18432) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (18432 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue11x14
