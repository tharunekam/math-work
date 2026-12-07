module
public import Sub1_5unit0
public import Sub1_5unit1
public import Sub1_5unit2
public import Sub1_5unit3
public import Sub1_5unit4
public import Sub1_5unit5
public import Sub1_5unit6
public import Sub1_5unit7
public import BlockConcatenate

@[expose] public section
namespace W844MiddleSlice4_1.RowCertificate.Sub1_5
open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit
theorem join7 : block 30110134441897 31110 1015808 32768 PLm NLm (primes7) r7 m7 = ⟨rough6, mask1_6, (-18826748 : Int), false⟩ :=
  unit7.down

theorem join6 : block 30110134441897 31110 1015808 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough6, mask1_6, (-38464599 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

theorem join5 : block 30110134441897 31110 1015808 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough6, mask1_6, (-58913767 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

theorem join4 : block 30110134441897 31110 1015808 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough6, mask1_6, (-80159280 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

theorem join3 : block 30110134441897 31110 1015808 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough6, mask1_6, (-102286399 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

theorem join2 : block 30110134441897 31110 1015808 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough6, mask1_6, (-125458285 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

theorem join1 : block 30110134441897 31110 1015808 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough6, mask1_6, (-149312961 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

theorem join0 : block 30110134441897 31110 1015808 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough5 mask1_5 = ⟨rough6, mask1_6, (-174052864 : Int), false⟩ :=
  block_join 30110134441897 31110 1015808 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 1015808 32768 PLm NLm g5 rough5 mask1_5 = ⟨rough6, mask1_6, (-174052864 : Int), false⟩ := join0
end W844MiddleSlice4_1.RowCertificate.Sub1_5
#print axioms W844MiddleSlice4_1.RowCertificate.Sub1_5.registered_group
