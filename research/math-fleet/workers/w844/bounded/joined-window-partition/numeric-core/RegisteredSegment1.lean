module
public import Row_check1_0
public import Row_check1_1
public import Micro1_2Full
public import Micro1_3Full
public import Micro1_4Full
public import Sub1_5Full
public import Micro1_6Full
public import Row_check1_7

@[expose] public section
local notation "ℤ" => Int
namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
theorem tail1_8 : raw 1015808 rest8 rough8 mask1_8 = 0 := rfl

theorem tail1_7 : raw 1015808 rest7 rough7 mask1_7 = (-21522137 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g7 rest8
    rough7 mask1_7 rough8 mask1_8 (-21522137 : ℤ) check1_7.down).trans
      (congrArg (fun q : ℤ => (-21522137 : ℤ) + q) tail1_8)

theorem tail1_6 : raw 1015808 rest6 rough6 mask1_6 = (-148006684 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g6 rest7
    rough6 mask1_6 rough7 mask1_7 (-126484547 : ℤ) Micro1_6.registered_group).trans
      (congrArg (fun q : ℤ => (-126484547 : ℤ) + q) tail1_7)

theorem tail1_5 : raw 1015808 rest5 rough5 mask1_5 = (-322059548 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g5 rest6
    rough5 mask1_5 rough6 mask1_6 (-174052864 : ℤ) Sub1_5.registered_group).trans
      (congrArg (fun q : ℤ => (-174052864 : ℤ) + q) tail1_6)

theorem tail1_4 : raw 1015808 rest4 rough4 mask1_4 = (-564522429 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g4 rest5
    rough4 mask1_4 rough5 mask1_5 (-242462881 : ℤ) Micro1_4.registered_group).trans
      (congrArg (fun q : ℤ => (-242462881 : ℤ) + q) tail1_5)

theorem tail1_3 : raw 1015808 rest3 rough3 mask1_3 = (-932807199 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g3 rest4
    rough3 mask1_3 rough4 mask1_4 (-368284770 : ℤ) Micro1_3.registered_group).trans
      (congrArg (fun q : ℤ => (-368284770 : ℤ) + q) tail1_4)

theorem tail1_2 : raw 1015808 rest2 rough2 mask1_2 = (-1544232689 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g2 rest3
    rough2 mask1_2 rough3 mask1_3 (-611425490 : ℤ) Micro1_2.registered_group).trans
      (congrArg (fun q : ℤ => (-611425490 : ℤ) + q) tail1_3)

theorem tail1_1 : raw 1015808 rest1 rough1 mask1_1 = (-2513085434 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g1 rest2
    rough1 mask1_1 rough2 mask1_2 (-968852745 : ℤ) check1_1.down).trans
      (congrArg (fun q : ℤ => (-968852745 : ℤ) + q) tail1_2)

theorem tail1_0 : raw 1015808 rest0 RLm (2^32768-1) = (-3472161549 : ℤ) :=
  (continue_block 30110134441897 31110 1015808 32768 PLm NLm g0 rest1
    RLm (2^32768-1) rough1 mask1_1 (-959076115 : ℤ) check1_0.down).trans
      (congrArg (fun q : ℤ => (-959076115 : ℤ) + q) tail1_1)

theorem segment_1015808 : raw 1015808 MLm RLm (2^32768-1) = (-3472161549 : ℤ) := by
  rw [complete_primes]
  exact tail1_0
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.segment_1015808
