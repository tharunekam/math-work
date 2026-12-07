module
public import Micro1_2Unit0
public import Micro1_2Unit1
public import Micro1_2Unit2
public import Micro1_2Unit3
public import Micro1_2Unit4
public import Micro1_2Unit5
public import Micro1_2Unit6
public import Micro1_2Unit7
public import BlockConcatenate

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_2
theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough3, mask1_3, (-58995360 : Int), false⟩ :=
  unit7.down

theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough3, mask1_3, (-122208796 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough3, mask1_3, (-189679151 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough3, mask1_3, (-262528596 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough3, mask1_3, (-340635767 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough3, mask1_3, (-424495144 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough3, mask1_3, (-514016591 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g2 rough2 mask1_2 = ⟨rough3, mask1_3, (-611425490 : Int), false⟩ := join0
end Micro1_2
end W844MiddleSlice4_1.RowCertificate
#print axioms W844MiddleSlice4_1.RowCertificate.Micro1_2.registered_group
