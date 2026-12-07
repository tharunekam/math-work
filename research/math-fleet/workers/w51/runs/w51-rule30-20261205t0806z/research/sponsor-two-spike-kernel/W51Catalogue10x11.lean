module

public import W51TwoSpikeCover

@[expose] public section
namespace W51.Catalogue10x11
open Ruliology.CellularAutomata.Rule30MassCounterexamples (cut)
open Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix (row)
open Ruliology.CellularAutomata.Rule30PeriodTwoMass (tr gstep)
open Ruliology.CellularAutomata.Rule30SevenSpacedSpike.SevenSpikeGReplay (Tape Valid)
open W51.TwoSpikeCover (Cover tape_leaf branch finish suffix_deadline)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 120000

private def tape : Tape := ⟨3072, 28, 256, 0x56d9003000100b348df4f8265ba13a6c700cb8351f7868156e803f6c40177846a0e2b81e78ac6aff301323ae65a32826f649390b002dfee7995df81f54cdb2217027c33188b3682247b7b111402004db52b7b81447ca18ac301177710978283ec97068c800195cc34bfcf830e5b9ef54700591112a0068031399503440376c2dd42ab83e09720ec730319d838f4b283a2da1cdd300266efa2105f81c08ec24a9702e935b68cb6823b09e4099403e6c9cdd3fb81e65abae343022e5100ac0282ba90c41b0002898595774f836e79a18ec700ca7bfd4f8681b51a137ec40046005b962b820f94d907f3020e46b8d2328081ce80b8b00079cd064ddf80cb20729a170099f3faf336832b1f8c49140018b63ff37b817f891772c3005c9194bf8283fdb11ad48002390b9fe7cf809287153d47030c5d07f80683d6fe94db4401a8ed559aab837a44e7c47301bd54cf7cb280e1036ea5300262de6f985f81de5e0e6297001ca40c64b68241d327619400f1152a1bfb8060a74b1b43038ab9171402804f2905c3000268f4901f4f811ccfca66c700e0c821378680c30cce36c401f8798ece2b820cc24f6ff3005dd2079a3281845b2550b001c9e13ad5df82ba47d9e21701bb8638cb36815ab025511402527e8e6b7b82e45c144ac302955414d78283dfe515cc80029158fb7fcf82c738da354701aaf900e00681e024a5c344019cfb6e82ab811bd02c2c7300c4a6e134b283852ab99d3001ae48ea505f818832a90a9701057443ccb680a921bcc9940383b79a93fb82dc1d5f23430088e9d6ec0282b8b97f5b0002068c7bb74f8212a2d3cec7003bc6bf0f86822336963ec4017632fc562b83e5a27cc7f30036b5b112328152d038f8b002f35b9b8ddf81b19de65a170060925133368167412409140029df44337b82d83c6eb2c3023ccdf37f828265854f148001236a3e27cf817b07167d47000c88f83806806d68389b44001a913fdaab82293c82047303d41f93bcb281d37ae965300217337c585f81a7eebda29701d75b9ea4b6828ed5c9a194007673905bfb82a7f2315b43020771c0d4028057998283000190aa655f4f803639b326c7021c1dd9778681b89d9976c40368f83e8e2b800484072ff300d35ab2da3282ead7b010b002fd7e1315df83f8613da217030c54270b3683e42b099114003e8f47ab7b81bbf3050ac30393179b1782808f96a80c800142f48f3fcf8147c811754700c40fde200682bb7230834402dd1871c2ab807a784a6c730328a2ec74b2824f93765d30028ae4ef905f8067a07cca9703fee38c0cb681a25d4f8994026d0eb253fb80dcae50634303144e3b2c0282f2d91d9b0003aff7a8f74f80007ab40ec700aa84cdcf868253112dfec403cc8245162b8274f8b487f303567eba52328200309d38b00288a33bcddf83c874a21a170082bc9773368262e467c9140359b82a737b8259ed3af2c302834a6f3f8281fe00005480002259f467cf805ced22bd4703792a1c780682b4a3645b44014796211aab803f7102447301b15234fcb280c9cb242530013ef04a185f8057081ae2970269a084e4b680068b88e194001441969bfb81afb73b9b4300b926f494028098ebc64300021d723a9f4f814201a9e6c703f52b34b78681b48e3db6c4003076eb4e2b820194a1eff300ff379a1a3283e1840bd0b00385c4f755df819db40c62170218ba7a4b36801fb09cd11402391001eb7b81b864a7cac301a949b6578280109aae4c8001e22dddffcf82ce66a6b5470248c75f600682ac6b074344003d5ca302ab811ac883ac73020c6738b4b2839dece21d30025805e4d05f82eff88e8a970359bcda4cb6809f36b2499401e3483013fb824548daa34302fbab986c028262fd91db000249b48f374f831a09a34ec701534ada8f8680ea0573bec4029725ffd62b830f8ce047f300577bc6923283279bc678b0010be5130ddf81c0b2a7da1700755253b33683e2f2b0891400c63426b37b83ca454a32c30289ded9ff8283cbcc84948002a5e992a7cf821ffa3cfd47006cd38eb80683f145e31b4402c06a0e5aab81c017b88473005466413cb2808524aee53002b46f94d85f83293c7a2297016927af24b6817328bf2194025efad9dbfb825cdc48db4301b5d09c54028000000003000⟩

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
                (tape_leaf tape sound 19 8 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 72 128 11 (by decide) (by decide +kernel)))
              (branch (a := 40) (p := 64)
                (tape_leaf tape sound 19 40 128 9 (by decide) (by decide +kernel))
                (tape_leaf tape sound 19 104 128 11 (by decide) (by decide +kernel))))
            (branch (a := 24) (p := 32)
              (branch (a := 24) (p := 64)
                (tape_leaf tape sound 19 24 128 9 (by decide) (by decide +kernel))
                (branch (a := 88) (p := 128)
                  (tape_leaf tape sound 19 88 256 13 (by decide) (by decide +kernel))
                  (branch (a := 216) (p := 256)
                    (branch (a := 216) (p := 512)
                      (tape_leaf tape sound 19 216 1024 19 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 19 728 1024 17 (by decide) (by decide +kernel)))
                    (branch (a := 472) (p := 512)
                      (tape_leaf tape sound 19 472 1024 18 (by decide) (by decide +kernel))
                      (tape_leaf tape sound 19 984 1024 17 (by decide) (by decide +kernel))))))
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
    ∃ d, d≤19 ∧ gstep (tr (row n 3072)) (cut n+d)=false :=
  finish (q := 3072) cover (by decide +kernel) n hn

/-- The same bound holds for every finite row with the same relevant suffix bits. -/
theorem arbitrary_tail (n tail : Nat) (hn : 0<n)
    (same : tail % 2^(19+1) = (3072 : Nat) % 2^(19+1)) :
    ∃ d, d≤19 ∧ gstep (tr (row n tail)) (cut n+d)=false :=
  suffix_deadline deadline n tail hn same

#print axioms deadline
#print axioms arbitrary_tail
end W51.Catalogue10x11
