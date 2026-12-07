module
public import Row_check0_0
public import Row_check0_1
public import Sub0_2Full
public import Sub0_3Full
public import Sub0_4Full
public import Row_check0_5
public import Micro0_6Full
public import Row_check0_7

@[expose] public section
local notation "ℤ" => Int
namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
theorem tail0_8 : raw 983040 rest8 rough8 mask0_8 = 0 := rfl

theorem tail0_7 : raw 983040 rest7 rough7 mask0_7 = (-22735212 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g7 rest8
    rough7 mask0_7 rough8 mask0_8 (-22735212 : ℤ) check0_7.down).trans
      (congrArg (fun q : ℤ => (-22735212 : ℤ) + q) tail0_8)

theorem tail0_6 : raw 983040 rest6 rough6 mask0_6 = (-155849479 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g6 rest7
    rough6 mask0_6 rough7 mask0_7 (-133114267 : ℤ) Micro0_6.registered_group).trans
      (congrArg (fun q : ℤ => (-133114267 : ℤ) + q) tail0_7)

theorem tail0_5 : raw 983040 rest5 rough5 mask0_5 = (-338213247 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g5 rest6
    rough5 mask0_5 rough6 mask0_6 (-182363768 : ℤ) check0_5.down).trans
      (congrArg (fun q : ℤ => (-182363768 : ℤ) + q) tail0_6)

theorem tail0_4 : raw 983040 rest4 rough4 mask0_4 = (-589656912 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g4 rest5
    rough4 mask0_4 rough5 mask0_5 (-251443665 : ℤ) Sub0_4.registered_group).trans
      (congrArg (fun q : ℤ => (-251443665 : ℤ) + q) tail0_5)

theorem tail0_3 : raw 983040 rest3 rough3 mask0_3 = (-969537842 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g3 rest4
    rough3 mask0_3 rough4 mask0_4 (-379880930 : ℤ) Sub0_3.registered_group).trans
      (congrArg (fun q : ℤ => (-379880930 : ℤ) + q) tail0_4)

theorem tail0_2 : raw 983040 rest2 rough2 mask0_2 = (-1600119710 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g2 rest3
    rough2 mask0_2 rough3 mask0_3 (-630581868 : ℤ) Sub0_2.registered_group).trans
      (congrArg (fun q : ℤ => (-630581868 : ℤ) + q) tail0_3)

theorem tail0_1 : raw 983040 rest1 rough1 mask0_1 = (-2573104100 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g1 rest2
    rough1 mask0_1 rough2 mask0_2 (-972984390 : ℤ) check0_1.down).trans
      (congrArg (fun q : ℤ => (-972984390 : ℤ) + q) tail0_2)

theorem tail0_0 : raw 983040 rest0 RLm (2^32768-1) = (-3533560522 : ℤ) :=
  (continue_block 30110134441897 31110 983040 32768 PLm NLm g0 rest1
    RLm (2^32768-1) rough1 mask0_1 (-960456422 : ℤ) check0_0.down).trans
      (congrArg (fun q : ℤ => (-960456422 : ℤ) + q) tail0_1)

theorem segment_983040 : raw 983040 MLm RLm (2^32768-1) = (-3533560522 : ℤ) := by
  rw [complete_primes]
  exact tail0_0
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.segment_983040
