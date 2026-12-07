module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue12x25
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨33558528, 14336, 512, 0x22000800400018debe60400008ce1e80400012ff08e04000106d660040001e7ec46040003b612c8040002f0b06e04000000d1800400001582e60400029968e80400021f858e040001536360040001d2c5460400029f43c8040003ceb96e040003fb9c80040002d5dfe6040001e7b5e80400004dcc8e04000279a2600400029848460400029f2ec8040003224c6e040002280d800400034a06e6040002309ce80400039a398e040001bf87600400023a994604000279a7c8040003a53d6e04000398e88004000287e3e6040002d889e804000184b88e040003826e6004000241e4460400028b2ac804000008086e040000be4980040000146ae6040000a7d0e8040003a97d8e04000334bb60040000dc9d46040002d2bbc8040003add16e0400005544800400014567e604000360ede8040002ad348e040001dcea60040003d0f0460400019a26c8040001b9646e040001fb858004000036fee604000064b4e8040002c1518e0400032acf6004000399f146040000e16fc8040003ab256e040002b220800400035e0be60400003801e804000266d08e040001d7f66004000039cc46040001acf2c80400000a906e04000388b1800400002e62e6040003a208e80400008a658e040003c4c360040001b8a54604000312e3c8040001e2996e040003773c80040002ddffe60400025855e8040001432c8e0400009d0260040001d068460400030f0ec8040001a62c6e0400032d2d8004000227a6e604000321fce80400004b998e04000113e760040003c839460400030407c8040001ba9d6e040001b888800400036403e6040002e9e9e80400000c588e040003b6ce60040003a4c446040001068ac804000308686e04000028e980040003778ae6040001b0f0e8040001745d8e04000191db6004000395bd46040002e11bc804000231716e0400002be4800400039507e604000292cde8040002dad48e0400007b0a600400018a9046040000df86c8040003e8846e040002012580040003799ee60400022154e80400023d718e04000333af600400017a5146040002598fc8040001f0456e040002188080040003d76be60400035061e804000117708e0400017d56600400030d6c460400009292c80400019a306e040000c151800400020002e60400024de8e804000354058e0400020ce360040001094546040001a6c3c8040002dc396e040000441c80040001df5fe60400007335e80400003d4c8e0400025c2260040003b3c846040001feaec8040001cfcc6e040002c28d800400009986e6040000201ce8040003deb98e040001fa07600400020219460400029427c80400033dbd6e0400017568800400036763e6040000b809e804000111388e040001a1ee60040003106446040003f6aac804000097886e04000124c98004000059eae6040000bd50e8040000a2fd8e040001cc3b60040002f01d46040003db3bc80400003f516e0400039ec480040002aae7e60400019e6de804000100b48e0400023f6a600400020e704604000213a6c80400035be46e040000a60580040003ea7ee60400020834e804000040d18e040000fd4f60040001be7146040003ccefc8040001cca56e0400020fa0800400037e8be60400025081e804000118508e0400001a76600400016f4c46040003c172c8040002eb106e040000843180040001e7e2e6040000e188e8040002e9e58e0400025a4360040001012546040003f963c804000127196e04000003bc80040001ed7fe604000379d5e8040003b0ac8e04000332826004000359e846040001028ec8040002cfac6e040002fead80040002fd26e6040001277ce8040002eb198e04000120676004000329b946040001b687c8040002f71d6e040002780880040001c983e60400022d69e8040003a6d88e040000424e60040000984446040003710ac80400024be86e040002c26980040000180ae60400011670e80400005cdd8e040000305b60040001683d460400005e9bc8040000e3f16e0400021264800400001e87e6040003fe4de804000168548e040000648a60040000401046040003a406c80400026a046e04000075a580040000951ee6040002ffd4e80400030af18e040003c72f6004000058d146040000c40fc804000140c56e040001420080040001c3ebe60400010ae1e8040003ddf08e040001e4d66004000341ec460400038412c8040003a2b06e0400034ad1800400013f82e60400003768e8040002f1858e0400030163600400018cc5460400004d43c804000078b96e040000c59c80040002efdfe60400011db5e804000003cc8e0400020ba260040002e248460400010d2ec8040002e84c6e040000ce0d800400036806e60400022e9ce804000300398e040001f98760040001ec994604000027a7c8040001833d6e0400018ae880040003fde3e6040003fe89e80400039eb88e040002d86e60040001d7e446040000052ac8040000be086e040003b849800400018e6ae60400039dd0e8040000df7d8e0400010abb600400031e9d46040003d0bbc80400029bd16e040003ff44800400008767e604000352ede804000277348e040000eeea6004000372f0460400005c26c804000257646e04000355858004000154fee6040001dab4e8040002fb518e04000304cf60040001d3f146040000536fc804000241256e040000142080040003440be6040003f201e80400002cd08e04000155f66004000357cc4604000286f2c8040000e8906e0400006eb1800400037062e60400038408e80400009c658e040002f2c360040003c6a5460400014ce3c8040001fc996e0400030d3c8004000007ffe6040002a655e8040000192c8e040002cf02600400031a6846040002e50ec80400002c2c6e040000db2d8004000079a6e6040002abfce804000039998e040000f9e760040001563946040002c207c8040003389d6e0400012a8880040001ca03e604000013e9e8040003c2588e04000154ce6004000176c446040003388ac80400030e686e040001a6e9800400029d8ae6040001cef0e8040003f25d8e0400033fdb60040002bbbd460400025b1bc804000377716e040000c9e4800400039f07e604000224cde804000188d48e040000150a60040001cc90460400014986c804000166846e040002db2580040000079ee6040002eb54e8040000df718e04000165af60040003485146040001c78fc8040001ee456e040003b28080040002496be6040000ea61e804000399708e040003ab5660040001336c460400017092c804000114306e0400008351800400030a02e604000343e8e80400000e058e040001cae360040000b745460400032cc3c804000166396e0400007e1c80040001ad5fe60400014d35e8040000d74c8e040002be226004000341c846040000f8aec804000161cc6e0400005c8d800400036f86e60400031e1ce804000300b98e0400031c07600400034c19460400017a27c8040000afbd6e0400036368800400025d63e6040000d609e80400038b388e04000293ee60040003aa644604000070aac804000159886e040002eac980040003cfeae60400014350e8040001d4fd8e0400017e3b60040001561d46040003d93bc804000079516e040002ecc48004000094e7e6040003986de804000102b48e040003716a60040003387046040000f5a6c8040002bde46e040002580580040001107ee6040001de34e8040001a2d18e0400016b4f60040000ac714604000006efc804000246a56e04000385a080040001088be6040002c281e80400027e508e040000c87660040000454c460400025b72c804000095106e04000242318004000359e2e6040000bb88e804000217e58e040001ec4360040000ab25460400035f63c804000301196e040001f5bc80040000bb7fe60400017fd5e8040003eaac8e0400021c82600400001fe8460400026c8ec804000241ac6e04000220ad800400026326e6040002ed7ce804000385198e0400017e676004000147b9460400031887c8040001a91d6e040002360880040002e783e6040001e769e8040001c0d88e040003284e60040001964446040000730ac804000059e86e0400037869800400009a0ae60400012070e8040003aedd8e040001565b60040000663d46040000e89bc804000355f16e0400010064800400024c87e6040001384de80400018a548e040000a28a60040001be1046040002ba06c80400038c046e0400035fa580040002bf1ee604000071d4e804000024f18e040002312f600400011ed1460400014a0fc804000346c56e04000000008004000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 36 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 36 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 36 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (tape_leaf tape sound 36 72 256 12 (by decide) (by decide +kernel))
                  (branch (a := 200) (p := 256)
                    (tape_leaf tape sound 36 200 512 13 (by decide) (by decide +kernel))
                    (branch (a := 456) (p := 512)
                      (branch (a := 456) (p := 1024)
                        (branch (a := 456) (p := 2048)
                          (branch (a := 456) (p := 4096)
                            (tape_leaf tape sound 36 456 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 4552) (p := 8192)
                              (tape_leaf tape sound 36 4552 16384 23 (by decide) (by decide +kernel))
                              (branch (a := 12744) (p := 16384)
                                (tape_leaf tape sound 36 12744 32768 26 (by decide) (by decide +kernel))
                                (branch (a := 29128) (p := 32768)
                                  (branch (a := 29128) (p := 65536)
                                    (tape_leaf tape sound 36 29128 131072 29 (by decide) (by decide +kernel))
                                    (branch (a := 94664) (p := 131072)
                                      (tape_leaf tape sound 36 94664 262144 31 (by decide) (by decide +kernel))
                                      (branch (a := 225736) (p := 262144)
                                        (branch (a := 225736) (p := 524288)
                                          (tape_leaf tape sound 36 225736 1048576 35 (by decide) (by decide +kernel))
                                          (tape_leaf tape sound 36 750024 1048576 36 (by decide) (by decide +kernel)))
                                        (tape_leaf tape sound 36 487880 524288 33 (by decide) (by decide +kernel)))))
                                  (branch (a := 61896) (p := 65536)
                                    (tape_leaf tape sound 36 61896 131072 29 (by decide) (by decide +kernel))
                                    (tape_leaf tape sound 36 127432 131072 30 (by decide) (by decide +kernel)))))))
                          (tape_leaf tape sound 36 2504 4096 19 (by decide) (by decide +kernel)))
                        (tape_leaf tape sound 36 1480 2048 18 (by decide) (by decide +kernel)))
                      (tape_leaf tape sound 36 968 1024 15 (by decide) (by decide +kernel))))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 36 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (tape_leaf tape sound 36 104 256 12 (by decide) (by decide +kernel))
                  (branch (a := 232) (p := 256)
                    (tape_leaf tape sound 36 232 512 13 (by decide) (by decide +kernel))
                    (branch (a := 488) (p := 512)
                      (tape_leaf tape sound 36 488 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 1000) (p := 1024)
                        (branch (a := 1000) (p := 2048)
                          (tape_leaf tape sound 36 1000 4096 20 (by decide) (by decide +kernel))
                          (tape_leaf tape sound 36 3048 4096 19 (by decide) (by decide +kernel)))
                        (branch (a := 2024) (p := 2048)
                          (branch (a := 2024) (p := 4096)
                            (tape_leaf tape sound 36 2024 8192 21 (by decide) (by decide +kernel))
                            (branch (a := 6120) (p := 8192)
                              (tape_leaf tape sound 36 6120 16384 23 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 36 14312 16384 25 (by decide) (by decide +kernel))))
                          (tape_leaf tape sound 36 4072 4096 19 (by decide) (by decide +kernel)))))))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 36 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 36 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 36 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 36 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 36 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 36 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 36 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 36 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 36 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 36 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 36 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 36 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤36 ∧ gstep (tr (row n 33558528)) (cut n+d)=false :=
  finish (q := 33558528) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(36+1) = (33558528 : Nat) % 2^(36+1)) :
    ∃ d, d≤36 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue12x25
