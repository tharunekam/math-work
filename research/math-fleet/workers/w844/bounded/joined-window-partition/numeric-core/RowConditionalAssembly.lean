module
public import RowSharedValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int
namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit

theorem from_checked_groups
    (check0_0 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g0 RLm (2^32768-1) = ⟨rough1, mask0_1, (-960456422 : ℤ), false⟩))
    (check0_1 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g1 rough1 mask0_1 = ⟨rough2, mask0_2, (-972984390 : ℤ), false⟩))
    (check0_2 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g2 rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : ℤ), false⟩))
    (check0_3 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g3 rough3 mask0_3 = ⟨rough4, mask0_4, (-379880930 : ℤ), false⟩))
    (check0_4 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g4 rough4 mask0_4 = ⟨rough5, mask0_5, (-251443665 : ℤ), false⟩))
    (check0_5 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g5 rough5 mask0_5 = ⟨rough6, mask0_6, (-182363768 : ℤ), false⟩))
    (check0_6 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g6 rough6 mask0_6 = ⟨rough7, mask0_7, (-133114267 : ℤ), false⟩))
    (check0_7 : PLift (block 30110134441897 31110 983040 32768 PLm NLm g7 rough7 mask0_7 = ⟨rough8, mask0_8, (-22735212 : ℤ), false⟩))
    (check1_0 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g0 RLm (2^32768-1) = ⟨rough1, mask1_1, (-959076115 : ℤ), false⟩))
    (check1_1 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g1 rough1 mask1_1 = ⟨rough2, mask1_2, (-968852745 : ℤ), false⟩))
    (check1_2 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g2 rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : ℤ), false⟩))
    (check1_3 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g3 rough3 mask1_3 = ⟨rough4, mask1_4, (-368284770 : ℤ), false⟩))
    (check1_4 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g4 rough4 mask1_4 = ⟨rough5, mask1_5, (-242462881 : ℤ), false⟩))
    (check1_5 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g5 rough5 mask1_5 = ⟨rough6, mask1_6, (-174052864 : ℤ), false⟩))
    (check1_6 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g6 rough6 mask1_6 = ⟨rough7, mask1_7, (-126484547 : ℤ), false⟩))
    (check1_7 : PLift (block 30110134441897 31110 1015808 32768 PLm NLm g7 rough7 mask1_7 = ⟨rough8, mask1_8, (-21522137 : ℤ), false⟩)) :
    raw 983040 MLm RLm (2^32768-1) = (-3533560522 : ℤ) ∧
    raw 1015808 MLm RLm (2^32768-1) = (-3472161549 : ℤ) ∧
    Joined.run 32768 2 983040 = (-7005722071 : ℤ) := by
  have tail0_8 : raw 983040 rest8 rough8 mask0_8 = 0 := rfl
  have tail0_7 : raw 983040 rest7 rough7 mask0_7 = (-22735212 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g7 rest8
      rough7 mask0_7 rough8 mask0_8 (-22735212 : ℤ) check0_7.down).trans
        (congrArg (fun q : ℤ => (-22735212 : ℤ) + q) tail0_8)
  have tail0_6 : raw 983040 rest6 rough6 mask0_6 = (-155849479 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g6 rest7
      rough6 mask0_6 rough7 mask0_7 (-133114267 : ℤ) check0_6.down).trans
        (congrArg (fun q : ℤ => (-133114267 : ℤ) + q) tail0_7)
  have tail0_5 : raw 983040 rest5 rough5 mask0_5 = (-338213247 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g5 rest6
      rough5 mask0_5 rough6 mask0_6 (-182363768 : ℤ) check0_5.down).trans
        (congrArg (fun q : ℤ => (-182363768 : ℤ) + q) tail0_6)
  have tail0_4 : raw 983040 rest4 rough4 mask0_4 = (-589656912 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g4 rest5
      rough4 mask0_4 rough5 mask0_5 (-251443665 : ℤ) check0_4.down).trans
        (congrArg (fun q : ℤ => (-251443665 : ℤ) + q) tail0_5)
  have tail0_3 : raw 983040 rest3 rough3 mask0_3 = (-969537842 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g3 rest4
      rough3 mask0_3 rough4 mask0_4 (-379880930 : ℤ) check0_3.down).trans
        (congrArg (fun q : ℤ => (-379880930 : ℤ) + q) tail0_4)
  have tail0_2 : raw 983040 rest2 rough2 mask0_2 = (-1600119710 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g2 rest3
      rough2 mask0_2 rough3 mask0_3 (-630581868 : ℤ) check0_2.down).trans
        (congrArg (fun q : ℤ => (-630581868 : ℤ) + q) tail0_3)
  have tail0_1 : raw 983040 rest1 rough1 mask0_1 = (-2573104100 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g1 rest2
      rough1 mask0_1 rough2 mask0_2 (-972984390 : ℤ) check0_1.down).trans
        (congrArg (fun q : ℤ => (-972984390 : ℤ) + q) tail0_2)
  have tail0_0 : raw 983040 rest0 RLm (2^32768-1) = (-3533560522 : ℤ) :=
    (continue_block 30110134441897 31110 983040 32768 PLm NLm g0 rest1
      RLm (2^32768-1) rough1 mask0_1 (-960456422 : ℤ) check0_0.down).trans
        (congrArg (fun q : ℤ => (-960456422 : ℤ) + q) tail0_1)
  have segment_983040 : raw 983040 MLm RLm (2^32768-1) = (-3533560522 : ℤ) := by
    rw [complete_primes]
    exact tail0_0
  have tail1_8 : raw 1015808 rest8 rough8 mask1_8 = 0 := rfl
  have tail1_7 : raw 1015808 rest7 rough7 mask1_7 = (-21522137 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g7 rest8
      rough7 mask1_7 rough8 mask1_8 (-21522137 : ℤ) check1_7.down).trans
        (congrArg (fun q : ℤ => (-21522137 : ℤ) + q) tail1_8)
  have tail1_6 : raw 1015808 rest6 rough6 mask1_6 = (-148006684 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g6 rest7
      rough6 mask1_6 rough7 mask1_7 (-126484547 : ℤ) check1_6.down).trans
        (congrArg (fun q : ℤ => (-126484547 : ℤ) + q) tail1_7)
  have tail1_5 : raw 1015808 rest5 rough5 mask1_5 = (-322059548 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g5 rest6
      rough5 mask1_5 rough6 mask1_6 (-174052864 : ℤ) check1_5.down).trans
        (congrArg (fun q : ℤ => (-174052864 : ℤ) + q) tail1_6)
  have tail1_4 : raw 1015808 rest4 rough4 mask1_4 = (-564522429 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g4 rest5
      rough4 mask1_4 rough5 mask1_5 (-242462881 : ℤ) check1_4.down).trans
        (congrArg (fun q : ℤ => (-242462881 : ℤ) + q) tail1_5)
  have tail1_3 : raw 1015808 rest3 rough3 mask1_3 = (-932807199 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g3 rest4
      rough3 mask1_3 rough4 mask1_4 (-368284770 : ℤ) check1_3.down).trans
        (congrArg (fun q : ℤ => (-368284770 : ℤ) + q) tail1_4)
  have tail1_2 : raw 1015808 rest2 rough2 mask1_2 = (-1544232689 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g2 rest3
      rough2 mask1_2 rough3 mask1_3 (-611425490 : ℤ) check1_2.down).trans
        (congrArg (fun q : ℤ => (-611425490 : ℤ) + q) tail1_3)
  have tail1_1 : raw 1015808 rest1 rough1 mask1_1 = (-2513085434 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g1 rest2
      rough1 mask1_1 rough2 mask1_2 (-968852745 : ℤ) check1_1.down).trans
        (congrArg (fun q : ℤ => (-968852745 : ℤ) + q) tail1_2)
  have tail1_0 : raw 1015808 rest0 RLm (2^32768-1) = (-3472161549 : ℤ) :=
    (continue_block 30110134441897 31110 1015808 32768 PLm NLm g0 rest1
      RLm (2^32768-1) rough1 mask1_1 (-959076115 : ℤ) check1_0.down).trans
        (congrArg (fun q : ℤ => (-959076115 : ℤ) + q) tail1_1)
  have segment_1015808 : raw 1015808 MLm RLm (2^32768-1) = (-3472161549 : ℤ) := by
    rw [complete_primes]
    exact tail1_0
  refine ⟨segment_983040, segment_1015808, ?_⟩
  change raw 983040 MLm RLm (2^32768-1) +
    (raw 1015808 MLm RLm (2^32768-1) + 0) = _
  rw [segment_983040, segment_1015808]
  decide
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.from_checked_groups
