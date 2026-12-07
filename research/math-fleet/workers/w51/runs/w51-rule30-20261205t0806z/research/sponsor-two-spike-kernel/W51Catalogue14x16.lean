module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue14x16
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨81920, 224, 512, 0x26010005000026a72b071b000b4ecf2c980037ef7215e300083e605cc0003fe205cb5b0010424fec5800354e992e2300333533ae80001c0d9e249b00350f2f3918000aba164d630004b2523f4000056f2980db0006b2c35fd8000189ec46a3002cb992d700002f9039dd1b001fa51606980012f3ca97e30038fa0ef2c00013b09e155b003f9226c658003d5dc89423002b6ed2c080001ea234f69b002d70b7a718003381671b63002e4dc7714000387d0292db003e58d0fdd80018655edca3001d1d669d00001e287b2f1b000f314e54980000dbaecde300312410c4c0000b3d07435b00286a49345800110c0cd623001040080680002e5fadbc9b000ab4834118002b7a5495630031f7506740001d0dba08db00000eea57d8003e1fde6ea30025bce88f00001d9853551b000cbc132e98002e2f651fe30025105abac00022998a7d5b0030b6e36e58002676173c23002ac9ecd88000083d51fe9b000e51e1af18003093b973630001ecc6e940001391e12adb0011876c85d800301aaaa4a3003f03b20500000c0469071b001735ad2c98001d9c6815e3002a94965cc000298ccbcb5b001ed37dec580010e23b2e2300170ee9ae80003a8544249b000e24813918002765344d63001129883f400016852380db000f140d5fd80030237246a30022d6ecd7000007db6fdd1b0021a2d00698002e260897e3002b7080f2c00031b964155b00176ee0c658003fed16942300259898c0800033d162f69b000e2f79a718000b89b51b63003de05d71400018c5d092db002d790efdd800018becdca3003dab749d00001937e92f1b002cd670549800219024cde3000c2c5ac4c0003ad069435b0024bf3f3458001995d2d6230021e22206800022c157bc9b003a1ce14118002cc96a95630009ad7e6740002cfed408db0014873857d8000137146ea3003202368f00003fc6b9551b00133c112e98002276871fe3000ea878bac0002537d87d5b00112a696e58000a926d3c2300101972d880002df2c3fe9b003693ebaf180023edd373630039a84ce9400033821f2adb0009504285d80026a740a4a30029ae440500000b7cff071b0007c6fb2c980009f6c615e3000061fc5cc00002adc9cb5b0019b41bec58000deb0d2e23000f303fae80001eeec2249b00082eeb3918000011124d63002bc8963f40002eb7fd80db001e15875fd80024fbb846a3000c1e26d70000188b7ddd1b000813ea0698000a73ae97e30002349af2c0001c5b22155b001168eac6580020b73c94230005f9fec0800010a668f69b00193ba3a718003223cb1b630003e773714000140bde92db0026bcc4fdd80026410adca300284bf29d000013082f2f1b003f9b6a549800059fbacde300320e3cc4c0001dcb2b435b0021825d34580011a338d62300057ee40680000e1ad1bc9b000113974118003cafc095630033db1467400001e75608db0013c9ae57d800117d8a6ea3000b0f0c8f00001b73cf551b00309baf2e9800006c811fe300159e5ebac0001868fe7d5b003c0b4f6e580007b7fb3c23002fea80d880003b8e95fe9b002b8fa5af18001687ad73630032516ae9400010927d2adb00006e8885d8000bbd7ea4a30010396605000031549d071b002e40492c980010d8fc15e30011919a5cc000269347cb5b003eb1a9ec580015589f2e2300343d55ae8000161b68249b000125d53918001807a04d630007b16c3f400001836780db002218995fd8003c06b646a3002466f8d700003f227bdd1b001adc0c0698001ae31c97e3003b58b4f2c0001b7558155b002efc5cc65800315432942300349f14c0800029245ef69b0039046da718003437b91b6300275c197140000cb15c92db0011ec3afdd800371b68dca300367a909d000008bb8d2f1b0003edd45498003506f0cde3001365f6c4c0000f67f5435b002229cb3458003040e6d6230031e09e0680003b9d7bbc9b002aea95411800071b8e9563001164ca6740002eb98808db000ae52c57d800309f306ea3002df8d28f000034d195551b0039538d2e980005bd931fe3002e6d2cbac00027a07c7d5b0025f1f56e58003c0c113c2300214afed8800036cc47fe9b0029f7efaf18000d7e87736300318810e940000c4ba32adb0034ea7685d800167244a4a30031add00500002877fb071b000d9f1f2c98003db4e215e30019f5505cc0003b2fd5cb5b0038637fec58000c50292e23000d8283ae800009aeee249b003fa9ff39180025c9c64d63001ca6c23f40000efc3980db001b4a535fd8002f1d3c46a3002f2c62d700000569a9dd1b00086ac606980033271a97e30001cfbef2c0003a424e155b000221f6c6580014e258942300367962c08000209304f69b0019b5c7a718000fb8f71b63000399b77140002998b292db001f88e0fdd800264a4edca3003612b69d00003bbf2b2f1b0028ad5e5498002ded5ecde30016bfc0c4c00009f557435b0032bf59345800081ddcd623001d1c580680000f865dbc9b003967f341180029aaa49563003004c06740000834ea08db0017a21a57d8002303ce6ea3001c9b988f000034dec3551b001d58432e980013b2351fe30021a2aabac0000bca1a7d5b002a73736e58002bf2a73c2300002f1cd880000795c1fe9b001f5f31af180012a469736300213b56e9400031f6f12adb001c08dc85d8001fb79aa4a3003cb9e20500000f1539071b0020049d2c98003ba57815e3003b77665cc000004cbbcb5b00122a0dec580034f40b2e2300025db9ae80001ecfb4249b00196dd13918003df6644d63000f59d83f400018f83380db00074dfd5fd80013666246a3002ca05cd700000dfabfdd1b003b99200698001064d897e300069e70f2c000069954155b0007b5b0c658003fb0e69423002fab08c08000025212f69b0019d649a71800088d051b630033adad7140003c24e092db001ffbdefdd80000d53cdca3001cf2249d00000b64592f1b001abbc05498002d31d4cde300151caac4c0000cbf99435b0012f9ef34580031e8e2d62300137372068000325807bc9b0026875141180030acba9563001a496e6740003c6dc408db003c36e857d800005fe46ea30039f0a68f0000015ba9551b00184ea12e980037d0971fe300175148bac0003b91c87d5b002b06996e580009a67d3c2300025fa2d880002bd3f3fe9b003d1edbaf18003982837363000dcbbce940003036cf2adb000fcd9285d8003b83d0a4a30021a93405000001a06f071b0033e1ab2c980021ba1615e3001c5eec5cc00027d0d9cb5b002da12bec580033085d2e230037f12fae8000396d32249b001d40db3918002476624d630023ab863f40002ade0d80db0034f4b75fd8001df0a846a300366636d7000039258ddd1b0039161a0698000456fe97e30015e7eaf2c0001a5e52155b002be8bac658000e780c9423001bf60ec08000316038f69b0011da13a718001c3dfb1b63001171a371400021376e92db001dfe34fdd8002459badca3000da6429d000000d1df2f1b001830fa5498000c9a8acde30005da0cc4c0002d8abb435b0021f60d34580009a548d623000b0f34068000005461bc9b002f35c74118000b5e1095630003bd44674000204e8608db0009dbbe57d8001cddba6ea30003c13c8f0000288eff551b00258a3f2e98002cd5511fe30035158ebac0003e136e7d5b000918ff6e58001ad6ab3c230030ee30d88000056665fe9b003eb9f5af180007ae5d73630000f41ae9400030e08d2adb0011dd5885d8001e5f4ea4a3002889d605000019380d071b0005dcf92c98003666ec15e300239f4a5cc0002dfdb7cb5b0024dc59ec5800081c0f2e23001075a5ae800005ce98249b002076a53918000357104d63001acafc3f400033869780db000529895fd8000ad3e646a3002553e8d7000006b2cbdd1b000f159c0698001bce8c97e300368144f2c00013a988155b003b7c4cc658001975a294230024e844c0800036600ef69b00040b1da7180022e4e91b63001cad0971400039b16c92db002ff82afdd8000ce9d8dca3000219609d000036f21d2f1b000e86245498003f9d80cde3000e30e6c4c0003aae85435b002e481b345800325f76d623001db20e0680000a5babbc9b001ee5854118003c533e95630005029a67400031e8d808db003077dc57d8001d6ce06ea30036d1028f00001847a5551b000c27fd2e98002d9c431fe3001c643cbac0001a6f6c7d5b003ed7256e580011b9213c23000e8beed88000387b57fe9b00090e1faf1800149c377363000a8800e9400018ab532adb002d714685d800302994a4a300000000050000⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 27 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 27 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 27 8 128 9 (by decide) (by decide +kernel))
                (branch (a := 72) (p := 128)
                  (branch (a := 72) (p := 256)
                    (branch (a := 72) (p := 512)
                      (tape_leaf tape sound 27 72 1024 16 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 27 584 1024 15 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 27 328 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 27 200 256 12 (by decide) (by decide +kernel))))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 27 40 128 9 (by decide) (by decide +kernel))
                (branch (a := 104) (p := 128)
                  (branch (a := 104) (p := 256)
                    (branch (a := 104) (p := 512)
                      (tape_leaf tape sound 27 104 1024 15 (by decide) (by decide +kernel))
                      (branch (a := 616) (p := 1024)
                        (branch (a := 616) (p := 2048)
                          (tape_leaf tape sound 27 616 4096 23 (by decide) (by decide +kernel))
                          (branch (a := 2664) (p := 4096)
                            (tape_leaf tape sound 27 2664 8192 25 (by decide) (by decide +kernel))
                            (branch (a := 6760) (p := 8192)
                              (tape_leaf tape sound 27 6760 16384 26 (by decide) (by decide +kernel))
                              (tape_leaf tape sound 27 14952 16384 27 (by decide) (by decide +kernel)))))
                        (tape_leaf tape sound 27 1640 2048 17 (by decide) (by decide +kernel))))
                    (tape_leaf tape sound 27 360 512 13 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 27 232 256 12 (by decide) (by decide +kernel)))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 27 24 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 27 88 128 11 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 27 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 27 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 27 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 27 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 27 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 27 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 27 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 27 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 27 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 27 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤27 ∧ gstep (tr (row n 81920)) (cut n+d)=false :=
  finish (q := 81920) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(27+1) = (81920 : Nat) % 2^(27+1)) :
    ∃ d, d≤27 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue14x16
