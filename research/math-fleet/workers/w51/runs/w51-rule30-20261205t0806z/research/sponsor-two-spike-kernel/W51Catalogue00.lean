module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue00
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨1, 28, 256, 0x64c800000042cdba6f27c041b09852e38042a8c5e2434042e45f46e2004257d0ca95c0406e9b567980406831c09940430c08a0d80043a4554f6fc040d884308b8043afade61b4040ad285a0a00402b0cbb3dc041243789e18043d5b5cd4140413b691cc000403454f067c040115f20238040bbb620834041ec9c45220040226367d5c0421c25aab980428d1d48d940408a21b718004384a544afc041f570c7cb8041df93aedb4040dac9914a0040d7e08e7dc04113b128218042d80ebf81404175f48e0000415dab0927c0417f2ac0e38042ffd5cc4340431ef518e200411d899c95c0423bb1747980412d94c29940427e4322d80040ab95996fc040eecfba8b804014eb2c1b40430586c40a0040d370153dc04116dd9fe18043d0db8b414043da843ac00042fc44e667c04229baea2380430f581a834040ec89bf220042cc140dd5c041ce4618b980432ea55ad94040ee07f9180040a94d0aafc0430797e9cb80438910acdb404264eea74a00422f53e07dc0422d40a6218041fe7fa1814041fc1f1c00004164d9b327c04052599ee38041370b0643404042a99ae20040a2400695c04377509a798040c3e55c994040f9fd5cd800416bda436fc0439109bc8b80434f0bba1b4040369e2e0a00435c5a3f3dc040129d8de1804085b9894140439ad650c000427587dc67c040da659c23804353dbec834041724f69220041c5095bd5c040dd4e56b98041ed3a34d94043fa41731800408de5c0afc0433e1a33cb804020470adb40434212bd4a0040140a527dc043956ee4218042b5132b8140409c3352000043bfe6d527c0428337dce38041b74fd84340424db414e200407f35a095c04203591879804032691e994040d71bbed80040e650656fc042632c668b80429b17e01b40401a5ca00a0041eaeff13dc04292bf2be180436036df4140424eef66c0004174778a67c040806b26238042fd1c56834041d22c532200418f38b1d5c04126d5d4b98040bd47c6d9404093839d1800416166eeafc043c56aedcb8043b851d8db40424c34db4a004342aedc7dc041c29a2a218042b3650581404350ac1000004133d3bf27c043656b42e380433f2e124340406e2796e20041750a3a95c040fe0c6679804245b19099404225b730d80041aefb7f6fc0437a4e808b8041763e361b4040ba724a0a00427a0c6b3dc043087d79e1804030261d41404078550cc000421ca84067c043a16670238041c99f7083404289e5f5220041623317d5c043a71a3ab98041982418d9404084cc271800416b0db4afc0407fec57cb80406c6d3edb4043961c814a0043afaa3e7dc0419bdf78218040442caf8140416e36be00004202979927c04214a1d0e38043017c1c4340434e4f68e200437586cc95c041adbda4798040a90a52994041b480d2d80043dfb8c96fc0407888aa8b80420e4a1c1b404335a1140a00408fe8c53dc042a7086fe18040c665db414040028e2ac0004184063667c040f07f1a23804119ab8a834043add2ef220040e8719dd5c040e91328b9804053e46ad940423219291800418e469aafc043074919cb80400b069cdb40432c1bd74a0040263b107dc040a2eb36218042a4a0b18140404e5c6c0000434dc6c327c0434afc4ee38042e032964340407ba90ae20043c08ef695c0400ce60a798043e2778c9940401192ccd800431f49136fc043e4042c8b80405986aa1b4042096abe0a00404e316f3dc043d1141de180436127b941404300bd60c00042802ccc67c0411bdaac238042d681dc8340433963b9220040d831abd5c0439e8486b98040360404d94040639643180042c1b490afc0423c9f23cb8041e5855adb40423b3ecd4a00423066027dc040f72194218041cb131b8140439c91220000415f338527c0419d53ace380415a6fc8434040e27a84e200419e269095c040af7548798040ae12ee994043b1186ed800424532756fc0430367f68b80408d00701b40420fb1500a0041b28e013dc0401b64dbe1804050cd8f4140403f9b36c0004369c79a67c042b07e56238040bbafc6834042c08783220041db2341d5c0418c1244b980425651b6d94043e1c7cd180043fd7c7eafc04178007dcb804292c488db4041de742b4a0040bb05ec7dc0413a173a2180425a9a9581404000000000004⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 24 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (tape_leaf tape sound 24 0 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 24 4 8 7 (by decide) (by decide +kernel)))
      (branch (a := 2) (p := 4)
        (tape_leaf tape sound 24 2 8 7 (by decide) (by decide +kernel))
        (tape_leaf tape sound 24 6 8 7 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (branch (a := 1) (p := 8)
          (tape_leaf tape sound 24 1 16 9 (by decide) (by decide +kernel))
          (tape_leaf tape sound 24 9 16 10 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 24 5 8 7 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (branch (a := 3) (p := 8)
          (tape_leaf tape sound 24 3 16 10 (by decide) (by decide +kernel))
          (tape_leaf tape sound 24 11 16 9 (by decide) (by decide +kernel)))
        (branch (a := 7) (p := 8)
          (branch (a := 7) (p := 16)
            (branch (a := 7) (p := 32)
              (branch (a := 7) (p := 64)
                (tape_leaf tape sound 24 7 128 16 (by decide) (by decide +kernel))
                (branch (a := 71) (p := 128)
                  (branch (a := 71) (p := 256)
                    (branch (a := 71) (p := 512)
                      (tape_leaf tape sound 24 71 1024 22 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 583 1024 24 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 24 327 512 20 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 24 199 256 19 (by decide) (by decide +kernel))))
              (branch (a := 39) (p := 64)
                (tape_leaf tape sound 24 39 128 16 (by decide) (by decide +kernel))
                (branch (a := 103) (p := 128)
                  (branch (a := 103) (p := 256)
                    (branch (a := 103) (p := 512)
                      (tape_leaf tape sound 24 103 1024 24 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 24 615 1024 22 (by decide) (by decide +kernel)))
                    (tape_leaf tape sound 24 359 512 20 (by decide) (by decide +kernel)))
                  (tape_leaf tape sound 24 231 256 19 (by decide) (by decide +kernel)))))
            (branch (a := 23) (p := 32)
              (branch (a := 23) (p := 64)
                (tape_leaf tape sound 24 23 128 16 (by decide) (by decide +kernel))
                (tape_leaf tape sound 24 87 128 18 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 24 55 64 13 (by decide) (by decide +kernel))))
          (tape_leaf tape sound 24 15 16 10 (by decide) (by decide +kernel)))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤24 ∧ gstep (tr (row n 1)) (cut n+d)=false :=
  finish (q := 1) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(24+1) = (1 : Nat) % 2^(24+1)) :
    ∃ d, d≤24 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue00
