module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨69632, 28, 256, 0xd16f90440001030cf50a4f823416b559c702bdf4cd9086836f833309c401387ecf212b834dfae890f30211e843dd32821065b6ddb00210940eeadf80782621ed1701f7d7cae03680db0188a0140337eb66027b83eac53fb7c300811be51e8283fb2c9c6d80034caa4934cf810053a6ac4700f993018d0682d638e10644025a911c83ab8227904289730195f4496db2821fac1d9a30020e8ce6fd5f82337f0afb97005ab40b11b6814cacfe569402833955d8fb819743b47443002c41972b0280a3c44a000003ff4d3ede4f81053f2ea5c703d379e1c486820e68a88dc40070d88b952b8315969cacf300fe30418132802895eb41b001f844b09edf81907a1a611700f0d389cc36803d2e82b414039842fb767b82d98d8913c3031d305d9a8282572a083980000bfb0be0cf81ced49c404701e5dba641068321c78e8a4400184f74cfab82811ba95573020094f091b280215ad56e300366edc0895f82135d678f97025ebe095db6809be3f9229403d1c6ab1cfb81b58714504303605e8f7f0281c4ae271c00038d879c124f827f742781c70093f57998868298b12c31c4030b12fd392b807948d4e8f302c1d6838532823fdff045b000842f6d32df82f7db39751702e1e55c5836835af6f788140263111e2a7b82efeb053fc3011ba2e516828339a5127580014a2bb7cccf83474fd3d44701b72242350683237f417e4401bec8421bab83e16226317301106634b5b2822af3fdf2300278d484155f82cb9e29d3970293c86759b6817faa234e9400f70f09c0fb8181d2bb4c4303b38501430281760164380001598ef9664f8160ae813dc701698e140c8681f04d6d35c403b4215e0d2b81ce3eaf34f302cef854b93283d6e2a0b9b00331882e86df804f1a0179170237dcdd7436816cf5325c140300b7f67e7b808322751bc3022bc8f112828161c076a180029bbc21b8cf8292261d38470221cd31d9068068c280d24400a92ba0b7ab822e1246ad7300cce04a69b283f23374e63001be42e1815f82ded8ea67970040579c15b680c8467b7a9402625126a4fb81d84497c84300fa40ec5702837b9548a40003caaa8baa4f811c599db9c7002f7c85b08683a571a229c40023e0e9412b826c32fc30f3031715c03d32827872e57db002c6e776cadf828b2a32cd1702d7bda1c03681baaa87401400c12781e27b80f0cf8857c301f97b7fbe82816b4274cd8002ba474514cf83c3b7c84c4703b9893ead0681ba98d2a6440189e50763ab81479071a973022fc5118db2818448793a3003dac21fdd5f823c8b43db9701514439b1b6825e061bb6940289da4fb8fb83a68b42544303e1d0840b0281b1d136200001fee6e17e4f812894b085c70106b1c62486806279d52dc403cf204e752b82529916ccf3012b4b89213280478c0861b00227ad84fedf82ed305b011703b8c2626c368004144a941401b49d26d67b81d29bc4f3c3009670b63a8280681a2819800269452e80cf829649aae04700c52744e106801d392dea4401e834b82fab80fcf78a7573023fb98a31b2800722024e300367729d695f81ba16e6af9701749e8c7db6811b36c7029400cac06a7cfb81244c18f0430172c8675f0281f400eb7c00000e4d01324f802cf9d5a1c702fe246e388680d90518d1c4026fec23992b8025185948f3017ca23aa5328380594ba5b0028fda8b92df8123a43f551703aa86ea383683d86e742814033611478a7b80804a0edfc303136621b68281ca85ba55800374d2f26ccf82cd7fb034470388a46d150682089cc7de44021627913bab811025885173026aa5cad5b28103f3445230004a1927355f80fcfde83397026437d339b6835c80c9ae940142f87420fb80334fdc6c43018f95d763028029aaa6d8000299d227864f833607029dc700db6faf2c8683bee2c815c400108e37ed2b80321d4614f3003f4595193283aea0e799b0015d401c26df80b4e26e591700bc1457543680b8ab477c1402fd0ec8de7b816ea54a3bc301649e217282834e0434c18002eedd5798cf83adcda35847005e1ad5b906813f01ad72440349d8dd57ab82f117c70d7300113aa209b283cf2d4a863002bf2827215f807dae84479703335fdcb5b681b0877b9a94038e62f604fb801f59052843034f534837028000000044000⟩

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
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 17 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 17 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (tape_leaf tape sound 17 456 1024 17 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 17 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 17 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 17 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 17 488 1024 15 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 17 1000 1024 17 (by decide) (by decide +kernel)))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 17 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 17 88 128 11 (by decide) (by decide +kernel)))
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
    ∃ d, d≤17 ∧ gstep (tr (row n 69632)) (cut n+d)=false :=
  finish (q := 69632) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(17+1) = (69632 : Nat) % 2^(17+1)) :
    ∃ d, d≤17 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x16
