module
public import Sub0_2unit0
public import Sub0_2unit1
public import Sub0_2unit2
public import Sub0_2unit3
public import Sub0_2unit4
public import Sub0_2unit5
public import Sub0_2unit6
public import Sub0_2unit7
public import BlockConcatenate

@[expose] public section
namespace W844MiddleSlice4_1.RowCertificate.Sub0_2
open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit
theorem join7 : block 30110134441897 31110 983040 32768 PLm NLm (primes7) r7 m7 = ⟨rough3, mask0_3, (-61011111 : Int), false⟩ :=
  unit7.down

theorem join6 : block 30110134441897 31110 983040 32768 PLm NLm (primes6 ++ primes7) r6 m6 = ⟨rough3, mask0_3, (-126119933 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit6.down join7

theorem join5 : block 30110134441897 31110 983040 32768 PLm NLm (primes5 ++ primes6 ++ primes7) r5 m5 = ⟨rough3, mask0_3, (-195690665 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit5.down join6

theorem join4 : block 30110134441897 31110 983040 32768 PLm NLm (primes4 ++ primes5 ++ primes6 ++ primes7) r4 m4 = ⟨rough3, mask0_3, (-270960781 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit4.down join5

theorem join3 : block 30110134441897 31110 983040 32768 PLm NLm (primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r3 m3 = ⟨rough3, mask0_3, (-351580004 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit3.down join4

theorem join2 : block 30110134441897 31110 983040 32768 PLm NLm (primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r2 m2 = ⟨rough3, mask0_3, (-437925286 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit2.down join3

theorem join1 : block 30110134441897 31110 983040 32768 PLm NLm (primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) r1 m1 = ⟨rough3, mask0_3, (-530113581 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit1.down join2

theorem join0 : block 30110134441897 31110 983040 32768 PLm NLm (primes0 ++ primes1 ++ primes2 ++ primes3 ++ primes4 ++ primes5 ++ primes6 ++ primes7) rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : Int), false⟩ :=
  block_join 30110134441897 31110 983040 32768 PLm NLm _ _ _ _ _ _ _ _ _ _ unit0.down join1

theorem registered_group : block 30110134441897 31110 983040 32768 PLm NLm g2 rough2 mask0_2 = ⟨rough3, mask0_3, (-630581868 : Int), false⟩ := join0
end W844MiddleSlice4_1.RowCertificate.Sub0_2
#print axioms W844MiddleSlice4_1.RowCertificate.Sub0_2.registered_group
