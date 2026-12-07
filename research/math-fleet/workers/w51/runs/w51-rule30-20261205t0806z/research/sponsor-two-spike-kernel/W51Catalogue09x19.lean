module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue09x19
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨524800, 28, 128, 0x2644ae6008001ebda41dbcf823a77e5294703f6d1878c06829181d427440325fd007eab80210a98a87301fbfe8868b2806da33c293003aacbad4c5f825c03a58697016d44c670b6826bbbbc6594019740e3c7fb8097aed44743001e35fda00282a9152c27000353010a534f8048bbc132c7005c541f9b86804fff9b92c402e41587322b80acf6e6d3f301aa2a325e3280a6625174b001220bacd1df831376539e1701a5a93b1f36819d440cb514029d1e0d077b827c204ed6c303c2ab7e93828160992a3080015e1af10bcf82fd98e69947004ecbe59c06806b62135744024b2d822eab83ebc026b87301bd54ecd8b283f3df76f93000cd551f7c5f823218a3569703472d83c0b68196c5d5b5940011a23917fb838ffd6a774300d0534ed00281b1a326b70002e5ae80034f81ff542722c701166b1c6b86808db038e2c400f6658fc22b803da062e3f30091de322e32835d127cc4b002be5b12e1df83ab334d0e1701c4f6626f368029054bc51400d29bd7977b82a7541106c30290ce45038283235d9b008002c9ed2cdbcf831520f22947035818288c06837f841f2744038556f17eab811a65d7a87303f4930568b28207b8c1293002703f564c5f81d853868697010ec63770b680d4ae9565940386a482c7fb8150d4df474302d5b032a002808eb53f270000a7856b534f81ca618a32c70228da089b8683cecc1092c40082f898322b83de99cbd3f30322564d5e32822d138c74b00331ab5dd1df829bb9be9e170176a1441f36826df0bbb51402a293ca077b836327d7d6c30146e26f938283f671ab30800012dc460bcf831c000b9947021025ca9c06828528c85744028cf5932eab8383f44fb873031cfe03d8b28364a94bf93000b4bf9c7c5f83491f24569702665876c0b683c1e628b594021cf1c617fb83008903774303cede2bd0028169aab9b70001a4a7d5034f831ea30422c70026c23d6b868334ba8fe2c4025a4636c22b819c51ffe3f3002149d72e3281c877c1c4b000c0b481e1df834280200e1702d7ff456f3681b8f0e6c514033973cc977b80e51de006c3038b606403828000000200800⟩

private theorem sound : Valid tape := by
  constructor <;> decide +kernel

private theorem cover : Cover tape.q 19 0 1 :=
  branch (a := 0) (p := 1)
    (branch (a := 0) (p := 2)
      (branch (a := 0) (p := 4)
        (branch (a := 0) (p := 8)
          (tape_leaf tape sound 19 0 16 3 (by decide) (by decide +kernel))
          (branch (a := 8) (p := 16)
            (branch (a := 8) (p := 32)
              (branch (a := 8) (p := 64)
                (tape_leaf tape sound 19 8 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 72 128 9 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 19 40 128 11 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 104 128 9 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (branch (a := 24) (p := 128)
                  (tape_leaf tape sound 19 24 256 14 (by decide) (by decide +kernel))
                  (branch (a := 152) (p := 256)
                    (tape_leaf tape sound 19 152 512 19 (by decide) (by decide +kernel))
                    (tape_leaf tape sound 19 408 512 18 (by decide) (by decide +kernel))))
                (tape_leaf tape sound 19 88 128 9 (by decide) (by decide +kernel)))
              (tape_leaf tape sound 19 56 64 6 (by decide) (by decide +kernel)))))
        (branch (a := 4) (p := 8)
          (tape_leaf tape sound 19 4 16 3 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 12 16 2 (by decide) (by decide +kernel))))
      (branch (a := 2) (p := 4)
        (branch (a := 2) (p := 8)
          (tape_leaf tape sound 19 2 16 2 (by decide) (by decide +kernel))
          (tape_leaf tape sound 19 10 16 3 (by decide) (by decide +kernel)))
        (tape_leaf tape sound 19 6 8 0 (by decide) (by decide +kernel))))
    (branch (a := 1) (p := 2)
      (branch (a := 1) (p := 4)
        (tape_leaf tape sound 19 1 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 5 8 0 (by decide) (by decide +kernel)))
      (branch (a := 3) (p := 4)
        (tape_leaf tape sound 19 3 8 0 (by decide) (by decide +kernel))
        (tape_leaf tape sound 19 7 8 0 (by decide) (by decide +kernel))))

/-- Every positive reference length gives a physical G-word violation by the recorded delay. -/
theorem deadline (n : Nat) (hn : 0<n) :
    ∃ d, d≤19 ∧ gstep (tr (row n 524800)) (cut n+d)=false :=
  finish (q := 524800) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (524800 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue09x19
