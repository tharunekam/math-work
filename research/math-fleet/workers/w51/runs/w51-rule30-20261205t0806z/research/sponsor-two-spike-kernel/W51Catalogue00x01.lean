module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00x01
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨3, 28, 256, 0xb69edc0000c3cae7e6c19dc28610c459fec311aecc0b67c11c774e9d68c247ef87f4d5c06db08b87b6c06a4070b36fc25eb8091c80c2d5932c9a1dc269c0ef8d7ec092d465ffe7c0409a1430e8c3919e1f3a55c2129f75af36c05ad3d234efc0ce26230c00c3ee6959659dc1bdb90585fec13b4fc67f67c1d7f3b37168c100d84218d5c12c8f0bf3b6c3dd0cd37f6fc113b7aa8080c2f8c2f7e61dc28acf2e317ec058aad89be7c2efb3ce3ce8c345b0b23655c3797a9dcb36c37b2a2e18efc1039b525800c0287c4e399dc32c8abb11fec296b9fce367c182d63f3568c3faff336cd5c28b41382fb6c24bc09eeb6fc03bb3dfb480c3a18ba4021dc124d8f3657ec0e0ab58c7e7c23ca6cd78e8c1a5362d6255c04bc304f736c330db1a0cefc2afc1fb0400c025a2848d9dc204d26addfec3319f2c4767c165bc400968c1366caf50d5c0493cefebb6c174a8feb76fc26417e31880c060a18bae1dc1c37155297ec11ace7e33e7c264bb7864e8c30861ad1e55c0b0dd34a336c23d6d9170efc0f0ffbbc000c2efbe73819dc1bca19619fec16383044b67c3837de5dd68c113d29b34d5c27b28b5c7b6c2ee82a5736fc212fbbadc80c34ca0eb5a1dc00bc8534d7ec3dd37b63fe7c2ce10e870e8c076134ffa55c2f0da976f36c32703b2f4efc307a931cc00c06273aea59dc373cf35c5fec05ad5193f67c0f163f1b168c17407a558d5c0bbf7a1b3b6c03c51ab3f6fc023f162c080c27cc0f6a61dc21c90a2717ec24e81e0dbe7c3b4052afce8c1cd10e37655c1b589eb0b36c1de302e58efc1c37c9e9800c03c6595799dc3d77a97d1fec0521b4ba367c33c0424f568c3b32c68acd5c305decf6fb6c1416c792b6fc2b36bcf7480c1109dbe421dc02e620ca57ec1f3b7e687e7c1bfcf97b8e8c38903b8a255c3d8cc2fb736c2068bf04cefc3592805c400c39dab35cd9dc3a447d41dfec211796f8767c348d7724968c2344d6610d5c07e0727abb6c3cd77faf76fc0ef4b7cd880c3f172ceee1dc06eeeb3e97ec2028fa473e7c2861db524e8c3e9bacc5e55c120d848e336c22a5d99b0efc21c34658000c0df7aa6419dc2847b2fd9fec301f0ea8b67c1a70a351d68c0f0d59b74d5c101a29207b6c12be2e4336fc377439f9c80c02a39da1a1dc22458720d7ec32806bb7fe7c1c98d95b0e8c0f155f4ba55c305cb622f36c2cf8ec1b4efc1d749c58c00c0b1327fe59dc206a83705fec2826b81ff67c27186c1f168c3b823cc98d5c1fa4b3b73b6c1b886a6ff6fc2ba1b5e0080c212694f661dc1aa7fbeb17ec22725611be7c12aad08bce8c070a83fb655c05d0e294b36c36c3da698efc30d2fbed800c36e810eb99dc3db725891fec19a60d86367c1816baeb568c0fc087fecd5c147c601afb6c31fab5c6b6fc30758173480c2d0b1d9821dc38e3a48e57ec0b008ca47e7c3f92edaf8e8c3b9ede2e255c274733a7736c18978668cefc35782a58400c2bb7b180d9dc0bd765a5dfec2eb4e67c767c23719178968c0c9924ed0d5c1b2cb5e6bb6c3513ecb376fc0b3b1d59880c3eccdc32e1dc069e741a97ec152fd80b3e7c2e1f294e4e8c2077fb89e55c358dc9c2336c03d257bf0efc043024a4000c12487df019dc30ef14599fec2fb2260cb67c27706045d68c0094bd7b4d5c15274ea47b6c02de8fff36fc0c857c65c80c1d9c9dfda1dc1c3c794cd7ec3bbb7a6bfe7c3b26f43f0e8c3809ac47a55c0d95008ef36c2b0da1374efc12d0adb4c00c0d06fde259dc2d3810945fec3cff60cbf67c35c1d613168c205f24bd8d5c3edd2b333b6c16919a0bf6fc16be6f64080c10c5470261dc23e3fc8f17ec2f1b5055be7c0defd047ce8c37410cef655c31977cf8b36c3d65596d8efc0fe0bfe1800c24f322df99dc167895251fec26d74112367c37d30d77568c11b366c2cd5c3fa9c42efb6c3652807ab6fc3fafa79f480c360e9f3c21dc1ad7b7d257ec173c66007e7c31321ec38e8c009346d2255c0d179bd3736c3e37b40ccefc0db00694400c0f74cd94d9dc0efeb9a9dfec024c31a0767c02fc619c968c0987a3990d5c3c272a82bb6c2dadea7776fc3d9e1bc5880c29d731c6e1dc1cc6531697ec0ab990cf3e7c29dd9fda4e8c1183bcdde55c3413e1a6336c38f598b30efc00000000000c⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 19 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 19 0 8 1 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 4 8 1 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 19 2 8 1 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 6 8 1 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 19 1 16 4 (by decide) (by decide +kernel))
          (branch (a := 9) (p := 16)
            (tape_leaf tape sound 19 9 32 6 (by decide) (by decide +kernel))
            (tape_leaf tape sound 19 25 32 5 (by decide) (by decide +kernel))))
        (branch (a := 5) (p := 8)
          (tape_leaf tape sound 19 5 16 3 (by decide) (by decide +kernel))
          (branch (a := 13) (p := 16)
            (tape_leaf tape sound 19 13 32 6 (by decide) (by decide +kernel))
            (branch (a := 29) (p := 32)
              (tape_leaf tape sound 19 29 64 9 (by decide) (by decide +kernel))
              (branch (a := 61) (p := 64)
                (branch (a := 61) (p := 128)
                  (branch (a := 61) (p := 256)
                    (branch (a := 61) (p := 512)
                      (tape_leaf tape sound 19 61 1024 19 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 19 573 1024 18 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 19 317 512 16 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 19 189 256 14 (by decide) (by decide +kernel)))
                (tape_leaf tape sound 19 125 128 12 (by decide) (by decide +kernel)))))))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (branch (a := 3) (p := 16)
            (branch (a := 3) (p := 32)
              (tape_leaf tape sound 19 3 64 9 (by decide) (by decide +kernel))
              (tape_leaf tape sound 19 35 64 10 (by decide) (by decide +kernel)))
            (tape_leaf tape sound 19 19 32 7 (by decide) (by decide +kernel)))
          (tape_leaf tape sound 19 11 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 19 7 8 1 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤19 ∧ gstep (tr (row n 3)) (cut n+d)=false :=
  finish (q := 3) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (3 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00x01
